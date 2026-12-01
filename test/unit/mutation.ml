(* Deliberate corruption of a proof: the mutation knobs (M1-T26), test-only.

   NOT a test binary: a helper module dune links into whichever suite names it
   (test_mutation, test_proof, test_justify, test_ladder), as mem_guard.ml and
   domain_helper.ml are. It lived in lib/proof/writer.ml as [Writer.Mutation] and the
   [corrupt_*] functions until M22-review-T9 (D-0296) moved it here; the writer keeps ONE
   door for it, [Writer.hook], which [Writer.create] always leaves at [None] and only
   [Writer.For_tests.create_hooked] fills. Read writer.ml's comment on [hook] for the five
   things that keep a knob out of a normal run.

   The mutation gate exists to show that a derivation is load-bearing: corrupt one
   step and the checker must reject. Until M1-T26 the corruption was applied to the
   emitted *text*, by awk, in scripts/mutate_proof.sh. That harness had to re-derive
   from the text what the writer already knew -- which token of a `pol` is a
   coefficient and which is a constraint reference, which ids are still live, which
   claim was emitted under a decision -- and it got one of them structurally wrong:
   every derived constraint carries a label and is cited by it, so
   *deleting* a step un-defines that label and the later citation fails to PARSE. The
   checker rejects, the lane goes green, and nothing about the derivation was tested.
   That is the failure mode D-0020 named (a lane verdict that does not test what it
   claims to: lin_unsat's refutation had a unit of slack that only mutation found), and
   it is not fixable in awk: the information needed to avoid it is in the writer, not in
   the output.

   So the knobs are typed and applied to the derivation as the writer emits it,
   GCS-style. A knob names a [kind] of corruption and a [site]; the site is matched
   against the [~origin] every rule emission already carries ("combine(2 summand(s),
   / 1)", "trace: y_ge_2 from 3 fact(s)"), so a lane says which derivation it is
   corrupting instead of hunting for it in the text.

   At most ONE corruption is applied per proof ([note] latches), because a lane that
   changed two things does not say which one the checker objected to.

   A knob that finds no site does NOT silently emit a clean proof and let the lane
   read the checker's "accepted" as slack: [fired] reports whether it fired and the
   caller must fail the lane when it did not. That is the same rule as the script's
   exit 3, moved into a value. *)

open Baguette_proof

type kind =
  | Perturb_coefficient
    (* `pol`: the first divisor `N d` becomes `N+1 d`, else the first multiplier
       `N *` becomes `N+1 *`, else the first literal axiom -- which is the
       coefficient 1 -- is doubled. The text knob `pol-coeff`, typed. *)
  | Swap_citation
    (* `pol`: the first constraint reference is replaced by a DIFFERENT one that is
       still live and not already cited in the same step. The writer knows the live
       set exactly (its tags plus the model rows, handed over as [~citable]), so unlike
       the text knob this cannot swap in a retired id and score a rejection that is
       really "that id is gone". *)
  | Truncate_derivation
    (* `pol`: keep only the leftmost operand and throw the rest of the derivation
       away. The step still yields its id and still BINDS ITS LABEL, so every later
       citation parses and the checker has to judge the derivation rather than the
       grammar. This is what the text knob `drop-line` was trying to be and cannot
       be under 3.0 -- see the note above, and M1-T26's table. *)
  | Drop_literal
    (* `rup`/`red`: drop the last term of the claim. Refused outright on a claim with
       fewer than two terms: dropping the only literal corrupts the CLAIM rather than
       the reason behind it, and a lane that does that says nothing about the reason
       (GCS dev_docs/constraints.md:1085). The refusal shows up as "did not fire". *)
  | Strengthen_rhs
(* `rup`/`red`: raise the degree by one, which strengthens the claim. Lowering it
   weakens the claim, which usually still checks and is therefore not a test. *)

type t = {
  kind : kind;
  site : string;
      (** matched as a substring of a rule's [~origin]; "" matches any origin *)
  occurrence : int;  (** 1-based, over the sites the knob can actually corrupt *)
}

let kind_name = function
  | Perturb_coefficient -> "perturb-coefficient"
  | Swap_citation -> "swap-citation"
  | Truncate_derivation -> "truncate-derivation"
  | Drop_literal -> "drop-literal"
  | Strengthen_rhs -> "strengthen-rhs"

let all_kinds =
  [
    Perturb_coefficient; Swap_citation; Truncate_derivation; Drop_literal; Strengthen_rhs;
  ]

(* Which rule a knob can corrupt. A knob is never applied to a rule it does not
   name: that is what stops "drop a literal" quietly doing nothing to a `pol` and
   the lane reading the resulting clean proof as a finding. *)
let corrupts_pol = function
  | Perturb_coefficient | Swap_citation | Truncate_derivation -> true
  | Drop_literal | Strengthen_rhs -> false

let corrupts_claim = function
  | Drop_literal | Strengthen_rhs -> true
  | Perturb_coefficient | Swap_citation | Truncate_derivation -> false

let make ?(occurrence = 1) ~site kind =
  if occurrence < 1 then
    invalid_arg "Mutation.make: occurrence is 1-based and must be >= 1";
  { kind; site; occurrence }

let describe m =
  Printf.sprintf "%s at site %S, occurrence %d" (kind_name m.kind) m.site m.occurrence

(* ------------------------- applying a knob ------------------------------- *)

(* One armed writer's knob and what it has done so far. *)
type state = {
  knob : t;
  mutable hits : int; (* corruptible sites the knob has passed over *)
  mutable note : string option;
      (* [Some description] once the knob has fired. Latched: one corruption per proof,
         so a rejection names one suspect. *)
}

let contains_sub ~needle hay =
  let n = String.length needle and h = String.length hay in
  if n = 0 then true
  else if n > h then false
  else
    let found = ref false in
    let i = ref 0 in
    while (not !found) && !i <= h - n do
      if String.sub hay !i n = needle then found := true;
      incr i
    done;
    !found

(* Whether the knob applies to a rule with this [~origin]. [note] latches, so this stops
   answering once the knob has fired: one corruption per proof. *)
let knob_applies st ~corrupts ~origin =
  st.note = None && corrupts st.knob.kind && contains_sub ~needle:st.knob.site (origin ())

(* Rewrite the FIRST node, in the order the step is written (reverse Polish, so an
   operand comes before the operator that consumes it), for which [f] returns a
   replacement. [None] when no node matches.

   This is the part the text harness could not get right. In `pol 3 4 *` the `4` is a
   multiplier and the `3` a constraint reference; awk has to guess that from the token
   that follows, and it guessed with a special case per shape. Here they are different
   constructors. These walks recurse; they run on the test models only. *)
let rec rewrite_first f (p : Writer.Pol.t) =
  match p with
  | Writer.Pol.Id _ | Writer.Pol.Axiom _ -> f p
  | Writer.Pol.Add (a, b) -> (
      match rewrite_first f a with
      | Some a' -> Some (Writer.Pol.Add (a', b))
      | None -> (
          match rewrite_first f b with
          | Some b' -> Some (Writer.Pol.Add (a, b'))
          | None -> f p))
  | Writer.Pol.Mul (a, k) -> (
      match rewrite_first f a with
      | Some a' -> Some (Writer.Pol.Mul (a', k))
      | None -> f p)
  | Writer.Pol.Div (a, k) -> (
      match rewrite_first f a with
      | Some a' -> Some (Writer.Pol.Div (a', k))
      | None -> f p)
  | Writer.Pol.Sat a -> (
      match rewrite_first f a with Some a' -> Some (Writer.Pol.Sat a') | None -> f p)
  | Writer.Pol.Weaken (a, v) -> (
      match rewrite_first f a with
      | Some a' -> Some (Writer.Pol.Weaken (a', v))
      | None -> f p)

let rec first_operand (p : Writer.Pol.t) =
  match p with
  | Writer.Pol.Id _ | Writer.Pol.Axiom _ -> p
  | Writer.Pol.Add (a, _) -> first_operand a
  | Writer.Pol.Mul (a, _) -> first_operand a
  | Writer.Pol.Div (a, _) -> first_operand a
  | Writer.Pol.Sat a -> first_operand a
  | Writer.Pol.Weaken (a, _) -> first_operand a

let rec cited_ids acc (p : Writer.Pol.t) =
  match p with
  | Writer.Pol.Id c -> c :: acc
  | Writer.Pol.Axiom _ -> acc
  | Writer.Pol.Add (a, b) -> cited_ids (cited_ids acc a) b
  | Writer.Pol.Mul (a, _) | Writer.Pol.Div (a, _) | Writer.Pol.Weaken (a, _) ->
      cited_ids acc a
  | Writer.Pol.Sat a -> cited_ids acc a

(* [citable] is the writer's: the model rows, which nothing retires, plus the derived ids
   still tagged live. Citing a retired id is a rejection about the DATABASE ("Trying to
   access constraint with ID N that has already been deleted"), not about the derivation
   -- the text harness had to reconstruct this set by replaying every `del` in the proof,
   which is where M1-T22's half-open off-by-one lived. A wrong answer there can only make
   the knob decline to fire, never manufacture a pass. *)
let apply_to_pol ~citable kind (p : Writer.Pol.t) =
  match kind with
  | Perturb_coefficient -> (
      let divisor = function
        | Writer.Pol.Div (a, k) -> Some (Writer.Pol.Div (a, k + 1))
        | _ -> None
      in
      let multiplier = function
        | Writer.Pol.Mul (a, k) -> Some (Writer.Pol.Mul (a, k + 1))
        | _ -> None
      in
      (* A bare literal axiom IS the coefficient 1, so doubling it is the same kind of
         perturbation as bumping a multiplier. *)
      let axiom = function
        | Writer.Pol.Axiom l -> Some (Writer.Pol.Mul (Writer.Pol.Axiom l, 2))
        | _ -> None
      in
      match rewrite_first divisor p with
      | Some q -> Some q
      | None -> (
          match rewrite_first multiplier p with
          | Some q -> Some q
          | None -> rewrite_first axiom p))
  | Swap_citation ->
      let cited = cited_ids [] p in
      let candidates = List.filter (fun c -> not (List.mem c cited)) (citable ()) in
      rewrite_first
        (function
          | Writer.Pol.Id c -> (
              (* Nearest id first, so the swap is a plausible off-by-one rather than a
                 wild jump -- the corruption an id counter would actually make. *)
              match
                List.sort
                  (fun a b -> compare (abs (a - c), a) (abs (b - c), b))
                  candidates
              with
              | x :: _ -> Some (Writer.Pol.Id x)
              | [] -> None)
          | _ -> None)
        p
  | Truncate_derivation ->
      let q = first_operand p in
      if q == p then None else Some q
  | Drop_literal | Strengthen_rhs -> None

(* The hook's [on_pol]: the expression to emit, and a record of what was done. A
   corruption that renders identically to the honest step has not happened, whatever the
   knob thinks: that guard is the in-emitter twin of the script's `cmp -s` check, and it
   is why a knob applied to a one-operand `pol` reports "did not fire" rather than
   producing a clean proof a lane would misread. *)
let corrupt_pol st ~citable ~origin (p : Writer.Pol.t) =
  if not (knob_applies st ~corrupts:corrupts_pol ~origin) then p
  else
    let m = st.knob in
    let render q = Writer.Pol.to_string_cited ~cite:Opb.label_of q in
    match apply_to_pol ~citable m.kind p with
    | Some q when render q <> render p ->
        st.hits <- st.hits + 1;
        if st.hits = m.occurrence then (
          st.note <-
            Some
              (Printf.sprintf "%s\n  origin: %s\n  before: pol %s\n   after: pol %s"
                 (kind_name m.kind) (origin ()) (render p) (render q));
          q)
        else p
    | _ -> p

(* The same for the claim rules, [rup] and [red].

   Which claim a lane corrupts is chosen by naming its [~origin], not by a heuristic
   over the text. That matters for the reason trap (GCS dev_docs/constraints.md:1085):
   dropping a literal from a reason is only a corruption when the literal traces back
   to a search DECISION, because anything a propagator derived is in the proof as a
   clause of its own and the checker has it either way. The text harness guessed at
   that by preferring a clause emitted between a level marker and the deletions that
   retired its level; a lane here states the derivation it means. *)
let corrupt_claim st ~origin (c : Opb.constr) =
  if not (knob_applies st ~corrupts:corrupts_claim ~origin) then c
  else
    let m = st.knob in
    let applied =
      match m.kind with
      | Drop_literal ->
          let ts = c.Opb.terms in
          let n = List.length ts in
          (* One-term claim: dropping its only literal corrupts the claim, not the
             reason. Refused, and the refusal reaches the lane as "did not fire". *)
          if n < 2 then None
          else
            Some
              ( { c with Opb.terms = List.filteri (fun i _ -> i < n - 1) ts },
                Printf.sprintf "dropped the last of %d terms" n )
      | Strengthen_rhs ->
          (* Raising the degree strengthens the claim, so the checker must reject it
             unless the honest claim was weaker than it needed to be. Lowering it
             weakens the claim, which usually still checks: not a test. *)
          Some
            ( { c with Opb.rhs = c.Opb.rhs + 1 },
              Printf.sprintf "degree raised from %d to %d" c.Opb.rhs (c.Opb.rhs + 1) )
      | Perturb_coefficient | Swap_citation | Truncate_derivation -> None
    in
    match applied with
    | Some (c', what) when Opb.constr_to_string c' <> Opb.constr_to_string c ->
        st.hits <- st.hits + 1;
        if st.hits = m.occurrence then (
          st.note <-
            Some
              (Printf.sprintf "%s (%s)\n  origin: %s\n  before: %s\n   after: %s"
                 (kind_name m.kind) what (origin ()) (Opb.constr_to_string c)
                 (Opb.constr_to_string c'));
          c')
        else c
    | _ -> c

(* ------------------------- the armed writer ------------------------------ *)

(* Each armed writer and its knob's state, found by physical equality. A suite arms a few
   hundred writers at most, so a list is enough and nothing needs to be forgotten. *)
let armed : (Writer.t * state) list ref = ref []

(* A writer that emits ONE deliberately wrong step, for the mutation gate. Off is not
   a setting here: a normal writer comes from [Writer.create] and cannot become this
   one. Nothing in lib/ or bin/ may name [Writer.For_tests.create_hooked], and
   test_mutation.ml greps the tree to check it. *)
let create_mutated ?comments ?audit ~mutation oc =
  let st = { knob = mutation; hits = 0; note = None } in
  let hook =
    {
      Writer.banner = describe mutation;
      on_pol = corrupt_pol st;
      on_claim = corrupt_claim st;
    }
  in
  let w = Writer.For_tests.create_hooked ?comments ?audit ~hook oc in
  armed := (w, st) :: !armed;
  w

(* What was corrupted, or [None] if the knob never found a site it could corrupt (or the
   writer was never armed).

   A lane MUST check this. A knob that did not fire leaves a perfectly honest proof,
   the checker accepts it, and a lane reading that acceptance as "the step was not
   load-bearing" would be reporting a finding about a corruption that never happened
   -- which is the shape of every bug this harness exists to catch. *)
let note w = match List.assq_opt w !armed with Some st -> st.note | None -> None
let fired w = note w <> None
