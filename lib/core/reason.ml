(* Reasons: WHICH FACTS justify a pruning, as declarative data.

   A pruning answers two questions, and since D-0026 (which settled D-0003, "what does
   higher-order explanation mean here?") two types answer them. This module is the
   first; [Explanation] is the second.

     - A *reason* -- which facts justify this pruning -- is declarative data over a
       variable scope, materialised into [Lit.t]s in exactly one place ([lits] below).
       It is not a thunk graph and not a closure per pruning. Laziness lives in *when*
       it is materialised, never in a captured environment.
     - A *justification* -- how the checker is convinced -- stays the reified
       cutting-planes expression in lib/core/explanation.ml: [Combine] with a divisor,
       [Weaken], [Model_row], [Term] recursing. That higher-order content is what D-0026
       calls its (a)-claim, and this module does not touch it.

   D-0026's worked example: for `2x + 3y <= 10` with `y >= 2` deriving `x <= 2`, the
   *reason* is the fact `y >= 2`; the *justification* is "add 3 times that fact to the
   row, then divide by 2".

   ---------------------------------------------------------------------------
   Why one fact type covers every propagator in lib/
   ---------------------------------------------------------------------------

   Every literal a reason needs is a BOUND FACT, `x >= v` or `x <= v`, so one shape,
   [{name; value; decl}] in a direction, covers every propagator, and the rule that drops
   a fact at its declared bound lives once, in [lit_of_fact]. The evidence, from before
   this module, when [Store.entry] carried a [unit -> Lit.t list] thunk: its five
   producers all produced bound facts.

     - [Linear.facts_of_snaps]  -- [Lit.ge]/[Lit.le] at a term's current bound, dropped
                                   when that bound is still the declared one;
     - [Ne.fixed_facts]/[moved_bound_fact] -- the same, twice, for a fixed variable;
     - [Bool2int.ge_fact]/[le_fact]        -- the same, with the same drop;
     - [Bool_clause.falsity_fact] -- [Lit.negate] of a clause literal, which for a
                                     `var bool` (declared over [0, 1], D-0007) is
                                     exactly [Lit.le name 0] or [Lit.ge name 1];
     - [Store.no_facts] -- the empty list, i.e. [none] here.

   Three of them carried their own copy of the "drop it at the declared bound" rule. The
   rule is not cosmetic: at the declared bound the order encoding's statement is the
   constant true (docs/PROOF-FORMAT.md section 3, [Encoding.ge]'s [Holds]), there is no
   literal to name, and a false disjunct in a trace line's tail is not a weakening -- it
   is a wrong line. Having it in one place is the point of "materialised in exactly one
   place"; having it in three was how [Bool_clause] came to carry a comment explaining
   that it is the one that must *not* drop (it never can: a `var bool`'s literal is false
   only because a bound moved).

   ---------------------------------------------------------------------------
   Non-narrowable, and what that rules out
   ---------------------------------------------------------------------------

   A fact freezes its [value] at the moment the propagator read it. It is NOT "whatever
   bound this variable has when someone asks", which is GCS's [Narrowable*] shape and
   the exact opposite of invariant I-X6: a reason materialised later must render the
   derivation as of the moment of the pruning, not as of now. There is deliberately no
   constructor here that names a variable without its value, and [lits] takes no store:
   it *cannot* read live state, so the I-X6 obligation on this half is discharged by the
   type rather than by a reviewer noticing. (The [Explanation] half still needs the
   discipline, because a [Deferred] thunk can close over anything; see I-X6 and
   [Linear.snapshot_source].)

   [name] is the FlatZinc identifier, frozen the same way -- nothing renames a variable,
   and a reason must be spellable without holding the store.

   ---------------------------------------------------------------------------
   A reason may be MATERIALISED LATER, from the trail's history (D-0124, M7-T27 (a))
   ---------------------------------------------------------------------------

   [t] has two arms. [Facts] is the list above, built at the push. [Later] is a function
   that builds that same list on demand -- and the discipline that keeps the paragraph
   above true is that the function reads a [Store.history], the trail as it stood at a
   FIXED position (the pruning's own), never the live store. I-T1 freezes every trail
   position below an entry for as long as that entry is on the trail, and
   [Store.check_history] refuses a materialisation after they have been unwound, so a
   [Later] reason renders the derivation as of the moment of the pruning exactly as a
   [Facts] one does, and nothing that may have changed since is readable through it.

   Why it exists: a [Linear] pruning's reason is one fact per OTHER term of its row, and
   on the Challenge rows D-0123 measured when it located the memory wall (4 000 to 8 000
   terms, about two prunings per effective run) building those eagerly held 15 M
   facts and as many snapshot records on the trail after four search nodes, 1.2 GB per
   node. D-0026's "not a closure per pruning" was written against a closure over the LIVE
   store (GCS's [Narrowable*], and I-X6's own failure mode); a closure over a frozen
   history is laziness in WHEN the reason is materialised, which is what D-0026 asked for,
   with the captured environment a snapshot by construction rather than by copying.
   Nothing here memoises: a reason is asked for once by the trace and once per cut by
   analysis, and what a memo would keep is exactly the per-term list this arm exists not
   to keep. [empty] is carried so that [is_empty], which analysis asks per node, stays
   O(1); [Store.check_agreement] checks it against the materialisation under
   BAGUETTE_DEBUG. *)

module Lit = Baguette_proof.Lit

(* One bound a propagator read. [decl] is the variable's *declared* bound in the same
   direction, which is what decides whether the fact has a literal at all. *)
type fact =
  | At_least of { name : string; value : int; decl : int } (* x >= value *)
  | At_most of { name : string; value : int; decl : int } (* x <= value *)
  | Differs of { name : string; value : int }
  (* x <> value, where [value] was an INTERIOR HOLE of x when the fact was read. Built
     only when BAGUETTE_HOLE_FACTS is not [bounds] (M25-gap-T4, D-0325); see "A removed
     value as a fact" below. *)
  | Not_in of { name : string; lo : int; hi : int }
(* x not in lo..hi, lo < hi, every value of which was an interior hole: a RUN of removed
   values as one fact, under BAGUETTE_HOLE_FACTS=intervals only (D-0325, the interval
   variant). Its literal is [~x_in_lo_hi]. [not_in] builds a width-1 run as [Differs]. *)

(* A reason is the facts, in the order the propagator read them. Order is preserved
   through [lits] and no duplicate is dropped: what a trace line's tail contains, and in
   what order, is an artefact this project diffs byte for byte. *)
type t = Facts of fact list | Later of later | Rebuilt of later
and later = { compute : unit -> fact list; empty : bool }

(* [Rebuilt] (D-0275, M21-memory-T3) is a [Facts] list that is NOT KEPT: the same list,
   in the same order, rebuilt each time it is asked for from frozen data the propagator
   holds anyway -- a [Store.history] taken where the eager list read the store, and the
   propagator's static scope -- under exactly [Later]'s discipline (it reads the history,
   never the live store, and [Store.check_history] refuses it once the trail it reads is
   unwound). It is a separate arm from [Later] for what it stands for, not for how it is
   read: D-0124's [Later] replaced reasons whose eager list was the cost and
   [materialisations] counts those, a WORK counter the differential lanes record;
   [Rebuilt] replaces a list whose KEEPING was the cost (a gcc push names every variable
   of its scope, 3 300 facts and 160 KB per trail entry on warehouse, D-0275 section 2)
   and is not counted, so the counter reads what it read. This module memoises nothing
   for it; a producer may keep the list once it is first asked for (gcc does: an entry the
   trace writes is asked again by the settle walks and by conflict analysis, and an entry
   nothing asks for keeps nothing). *)

(* How many times a [Later] has been materialised since start-up. It is kept because the
   memo of the decision closure (lib/core/analysis.ml, [dependency_levels], M7-T27 (a3))
   is justified by this count moving; D-0124's addenda first measured it by hand. Read by
   the CLI under --stats and pinned by test_analysis.ml, which asks the same conflict
   twice and requires the second ask not to move it. A process-wide counter and not a
   per-store one, as [Store.history] reads are: a count, not state. *)

(* The counters this module writes (lib/core/counters.ml, D-0297), read through a
   module-local alias so an update costs what [incr] on a local ref did. *)
let tally = Counters.c

(* THE one place a stored reason becomes the facts it stands for. A [Later] reads its
   history here and nowhere else, and raises ([Store.check_history]) if that history has
   been unwound. *)
let facts_as_built = function
  | Facts l -> l
  | Later l ->
      tally.materialisations <- tally.materialisations + 1;
      l.compute ()
  | Rebuilt l -> l.compute ()

let of_facts l = Facts l

(* "This change rests on no facts at all."

   Never a default argument: there is one mutator per bound, and a caller with no facts
   writes [none] and is seen doing it. That is what folding I-P5 (every bound move
   carries the facts its trace line negates) into I-P4 (every change carries an
   explanation) buys. When [Store.set_lo] meant "no facts" silently and
   [set_lo_with_facts] was the opt-in, [int_ne] pruned factlessly from M1-T9 to M1-T17.
   [none] is the honest answer in exactly two places: a search decision (nothing derived
   it -- its literal enters the proof negated, in the branch nogood, D-0018/D-0037) and
   a test that is not exercising the proof. *)
let none : fact list = []
let is_empty = function Facts l -> l = [] | Later l | Rebuilt l -> l.empty
let at_least ~name ~decl value = At_least { name; value; decl }
let at_most ~name ~decl value = At_most { name; value; decl }

(* [x >= value] and [x <= value] together: a variable fixed at [value]. Negated by
   [Trace] they are [Encoding.ne_clause_lits]'s two halves, i.e. "x <> value". *)
let fixed_at ~name ~decl_lo ~decl_hi value =
  [ at_least ~name ~decl:decl_lo value; at_most ~name ~decl:decl_hi value ]

(* The fact that the *bound relevant to a coefficient's sign* currently sits where it
   does: [coeff >= 0] reads lo and states [x >= value], [coeff < 0] reads hi and states
   [x <= value]. This is D-0013's own case split, shared by every linear-shaped
   propagator so that the reason and the row's arithmetic cannot disagree about which
   bound was read. *)
let bound_for_coeff ~coeff ~name ~decl_lo ~decl_hi value =
  if coeff >= 0 then at_least ~name ~decl:decl_lo value
  else at_most ~name ~decl:decl_hi value

(* ---------------------------------------------------------------------------
   A removed value as a fact (M25-gap-T4, D-0325), behind BAGUETTE_HOLE_FACTS
   ---------------------------------------------------------------------------

   With the switch at [bounds] (the default) nothing below is ever built and every reason
   is the bound facts above: a propagator that reads an interior hole cites the facts of
   the entry that removed it (its REMOVER), recursively, and conflict analysis folds a
   settled-over hole the same way (lib/core/analysis.ml, "Holes"). D-0317 and D-0318
   measured what that costs on black-hole and open_stacks: the reasons become the
   transitive closure of their causes and the learned clauses name the decisions.

   The other settings let a reason state the removed value itself, [Differs] (`x <> v`),
   whose literal is the value literal [~x_eq_v] (Chuffed's `x != v`). A hole is then a
   node of the implication graph located at its remover, and 1UIP keeps it as one literal
   when the remover sits below the conflict level.

     [bounds]     today's reasons, byte for byte.
     [census]     the propagators state [Differs], and conflict analysis replaces each one
                  by its remover's facts before it does anything else, so the learned clause
                  is the one [bounds] learns; under BAGUETTE_DIAG=1 every conflict also
                  measures what the other two languages would have learned (the census of
                  D-0325 section 2).
     [values]     [Differs] is a node and stays one in the learned clause.
     [intervals]  as [values], with a run of removed values stated as ONE fact (the
                  interval variant, D-0325 section 4).

   A variable on the BITS encoding has no ladder in the .opb to define [x_eq_v] over
   (lib/proof/encoding.ml), so it never gets a [Differs]: [cite_hole] answers [false] for
   it and its holes are folded as under [bounds]. Every family that reads holes holds its
   scope on the order encoding (lib/flatzinc/compile.ml's [held_families]), so this only
   reaches a hole an [int_ne] punched in a bits variable and a bound settled over. *)
type hole_mode = Hole_bounds | Hole_census | Hole_values | Hole_intervals

let hole_mode_name = function
  | Hole_bounds -> "bounds"
  | Hole_census -> "census"
  | Hole_values -> "values"
  | Hole_intervals -> "intervals"

(* Read once. Anything else FAILS, the discipline of BAGUETTE_MINIMISE. *)
let hole_mode =
  ref
    (match Sys.getenv_opt "BAGUETTE_HOLE_FACTS" with
    | None | Some "" | Some "bounds" -> Hole_bounds
    | Some "census" -> Hole_census
    | Some "values" -> Hole_values
    | Some "intervals" -> Hole_intervals
    | Some v ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_HOLE_FACTS=%S is not a setting. Use bounds, census, \
              values or intervals."
             v);
        exit 2)

(* Which variables may carry a [Differs]: not a bits one. Set by [Justify.create] from the
   encoding; a store built without one (a unit test) cites every variable. *)
let hole_citable : (string -> bool) ref = ref (fun _ -> true)
let set_hole_citable f = hole_citable := f

(* Does a reason state the hole [v] of [name] as [Differs]? The one test every producer
   asks, so that the switch is read in one place. *)
let cite_hole name =
  (match !hole_mode with Hole_bounds -> false | _ -> true) && !hole_citable name

let differs ~name value = Differs { name; value }
let not_in ~name lo hi = if lo = hi then Differs { name; value = lo } else Not_in { name; lo; hi }

(* Under [intervals]: the [Differs] of one variable whose values are consecutive, merged
   into one [Not_in] per maximal run, each at the place of its run's first fact; every
   other fact in place. A reason states the same set of removed values either way; the
   interval form names a run once (GCS's [not_in_range], D-0325 section 1). Identity under
   the other settings. *)
let coalesce (facts : fact list) =
  if !hole_mode <> Hole_intervals then facts
  else
    let by_var = Hashtbl.create 8 in
    List.iter
      (function
        | Differs { name; value } ->
            Hashtbl.replace by_var name
              (value :: Option.value (Hashtbl.find_opt by_var name) ~default:[])
        | At_least _ | At_most _ | Not_in _ -> ())
      facts;
    if Hashtbl.length by_var = 0 then facts
    else
      (* value -> its run, for every variable with two consecutive removed values *)
      let run_of = Hashtbl.create 16 in
      Hashtbl.iter
        (fun name vs ->
          let vs = List.sort_uniq Int.compare vs in
          let rec go start prev = function
            | v :: rest when v = prev + 1 -> go start v rest
            | rest ->
                if prev > start then
                  for v = start to prev do
                    Hashtbl.replace run_of (name, v) (start, prev)
                  done;
                (match rest with v :: rest -> go v v rest | [] -> ())
          in
          match vs with v :: rest -> go v v rest | [] -> ())
        by_var;
      let placed = Hashtbl.create 8 in
      List.filter_map
        (function
          | Differs { name; value } as f -> (
              match Hashtbl.find_opt run_of (name, value) with
              | None -> Some f
              | Some (lo, hi) ->
                  if Hashtbl.mem placed (name, lo) then None
                  else (
                    Hashtbl.replace placed (name, lo) ();
                    Some (Not_in { name; lo; hi })))
          | f -> Some f)
        facts

(* THE one place a stored reason becomes the facts it stands for (see [facts_as_built]),
   with D-0325's runs merged under [intervals] ([coalesce], the identity otherwise). *)
let facts r = coalesce (facts_as_built r)

(* --------------------------------------------------------------- materialisation *)

(* THE one place a reason becomes literals.

   [None] is "this fact has no literal": the bound is still the declared one, so the
   encoding states it as the constant true. Every caller that used to make this test for
   itself is now a caller of this function. *)
let lit_of_fact = function
  | At_least { name; value; decl } ->
      if value > decl then Some (Lit.ge name value) else None
  | At_most { name; value; decl } ->
      if value < decl then Some (Lit.le name value) else None
  | Differs { name; value } -> Some (Lit.ne name value)
  | Not_in { name; lo; hi } -> Some (Lit.negate (Lit.within name lo hi))

let lits_of_facts (l : fact list) = List.filter_map lit_of_fact l
let lits r = lits_of_facts (facts r)

(* --------------------------------------------------------------- the scope *)

(* The variable scope: every identifier this reason names, in order, without
   duplicates. Includes the variables whose fact does not materialise, because the
   scope is a property of what the propagator *read*, not of what the encoding happens
   to have a literal for.

   [Store.apply]'s agreement check (the two halves of D-0026 must name the same variables)
   reads this, and conflict analysis walks a reason's variables without materialising a
   single literal -- which is why this is here and not derived from [lits]. *)
let owners r =
  let t = facts r in
  let seen = Hashtbl.create 8 in
  List.filter_map
    (fun f ->
      let n =
        match f with
        | At_least { name; _ } | At_most { name; _ } | Differs { name; _ } | Not_in { name; _ }
          ->
            name
      in
      if Hashtbl.mem seen n then None
      else (
        Hashtbl.add seen n ();
        Some n))
    t

(* Per-fact accessors, for the agreement check: which variable, and which of its two
   bounds. Kept here rather than pattern-matched at the call site so that a third
   direction, if one is ever added, is a compile error in one place. *)
let fact_owner = function
  | At_least { name; _ } | At_most { name; _ } | Differs { name; _ } | Not_in { name; _ } ->
      name

(* Whether the fact is a BOUND ([At_least] or [At_most]). The two accessors below are
   about a bound and refuse a removed value: a caller that may meet one (only under
   BAGUETTE_HOLE_FACTS, D-0325) asks this first, so that a reader written for bounds alone
   fails loudly instead of reading a hole as a bound. *)
let is_bound = function At_least _ | At_most _ -> true | Differs _ | Not_in _ -> false

let fact_is_lower = function
  | At_least _ -> true
  | At_most _ -> false
  | Differs _ | Not_in _ ->
      invalid_arg "Reason.fact_is_lower: a removed value is not a bound (D-0325)"

(* The value the fact freezes. The conclusion check in [Store.apply] reads it, the one
   consumer that compares a fact against a *number* rather than only asking which
   variable and which direction it is about (M2-L0). For a removed value it is the value
   removed. *)
let fact_value = function
  | At_least { value; _ } | At_most { value; _ } | Differs { value; _ } -> value
  | Not_in { lo; _ } -> lo

(* The last value a fact is about: [hi] of a run, [fact_value] otherwise. *)
let fact_hi = function Not_in { hi; _ } -> hi | f -> fact_value f

(* A small integer per kind, for the tables that key a fact (table.ml's, element.ml's):
   0 a lower bound, 1 an upper bound, 2 a removed value, 3 a removed run. *)
let fact_kind = function At_least _ -> 0 | At_most _ -> 1 | Differs _ -> 2 | Not_in _ -> 3

let fact_to_string = function
  | At_least { name; value; decl } ->
      Printf.sprintf "%s>=%d%s" name value (if value > decl then "" else "[decl]")
  | At_most { name; value; decl } ->
      Printf.sprintf "%s<=%d%s" name value (if value < decl then "" else "[decl]")
  | Differs { name; value } -> Printf.sprintf "%s!=%d" name value
  | Not_in { name; lo; hi } -> Printf.sprintf "%s!in%d..%d" name lo hi

let to_string_facts (t : fact list) =
  match t with [] -> "-" | _ -> String.concat " " (List.map fact_to_string t)

let to_string r = to_string_facts (facts r)

(* --------------------------------------------------------------- the one channel *)

(* What a propagator hands over when it changes a domain: the reason AND the
   justification, together, in one value.

   One value carrying both makes a pruning without its facts a type error: there is no
   mutator that takes a justification alone, and [none] has to be written out. This is
   D-0026's "I-P4 and I-P5 collapse into one obligation". They were two: I-P4, every
   change carries an [Explanation.t], was enforced ([Store.apply] took one
   positionally); I-P5, every bound-moving mutator takes [~facts], was not (the facts
   were an extra argument on an opt-in sibling function, and the plain mutator silently
   meant [no_facts]).

   The two halves are separate *types* rather than one, because they answer D-0026's
   two different questions about the same pruning, and they are one *value* because a
   pruning has exactly one of each and nothing may pair them up later from two places.

   ---------------------------------------------------------------------------
   [concludes]: WHAT this pruning derived (D-0043)
   ---------------------------------------------------------------------------

   The third field answers the question the other two do not. [reason] says which facts
   were read and [justification] says how the checker is convinced, but neither says
   *what was derived*: an [Explanation.Combine] records a derivation whose content the
   checker recomputes, so a [pol] truncated to derive something strictly weaker than the
   bound the propagator actually set is accepted, silently (M1-T51 measured exactly
   that). [concludes] is that missing claim, and it is a [fact] because a bound claim is
   already this module's vocabulary -- D-0043 chose [reason.ml] over [explanation.ml] for
   that reason and so that no new [Explanation] constructor is spent on it.

   THE SPELLING, and why it is this one:

     - a **required record field** carrying an **optional value**, not an optional
       labelled argument with a default. [none] above is the precedent and the argument
       is the same one: a defaulted [?concludes] would let a pruning silently conclude
       nothing, which is [set_lo] silently meaning [no_facts] all over again -- the exact
       shape D-0026 removed when I-P5 collapsed into I-P4. A caller that concludes
       nothing writes [~concludes:None] and is seen doing it. It cost 13 call sites in
       [lib/] and 46 in [test/], which is the price of the property.

       THE COST IS THE PROPERTY, so relaxing this into a defaulted [?concludes] NEEDS A
       DECISION RECORD ARGUING THE POINT, not a cleanup commit. It will look like
       ceremony -- 59 call sites writing out a value most of them could have inferred --
       and it is the move D-0026 already reversed once, when a default that meant "no
       facts" turned into prunings that justified nothing. A default here would mean "no
       claim", and M1-T51 measured what an unstated claim costs: a [pol] truncated to
       derive something strictly weaker than the bound the propagator set is ACCEPTED,
       silently.
     - a [fact option] and not a [fact], because the [None] is principled rather than a
       coverage gap, and the partition is one the solver already draws:

         * a **pruning that moved a bound** concludes that bound -- [Some];
         * a **decision** concludes nothing ([None]): D-0037 settled that a decision is
           an assumption and not a derived bound, and nothing in the proof establishes
           it ([Justify.emit] refuses one outright). [Store.apply] enforces this
           direction rather than trusting it;
         * a **conflict** concludes falsity, not a bound -- [None]. It has no trail entry
           and no claim clause; its line is the nogood;
         * a **value removal** that punches an interior hole concludes `x <> v`, which is
           a two-literal clause over the order encoding ([Trace.hole_clause]) and NOT a
           bound fact -- [None]. This is the one [None] that is about the *type* rather
           than about the solver's own split, and it is stated here so that a reader
           does not take it for an omission: making it [Some] would need a disequality
           constructor, i.e. a decision record of its own.

   Where the value comes from: the bound the propagator is about to hand the store
   mutator, with the same [decl] it would use for a reason fact in that direction.
   [Store.apply] checks that agreement exactly -- same variable, same direction, same
   number -- which is what D-0043 says replaces M2-T8's looser "...or the fact has a
   support" arm for the conclusion half. *)
type justified = { reason : t; justification : Explanation.t; concludes : fact option }

let because ~concludes reason justification =
  { reason = Facts reason; justification; concludes }

(* The same channel with the reason's facts built on demand (D-0124, see the header's
   "materialised later"). [compute] must read
   a [Store.history] taken at the push and nothing live (see the module header); [empty]
   must equal [compute () = []], which [Store.check_agreement] asserts under
   BAGUETTE_DEBUG. [~empty] is required rather than defaulted for the reason [~concludes]
   is: a caller states what it knows and is seen doing it. *)
let because_later ~concludes ~empty compute justification =
  { reason = Later { compute; empty }; justification; concludes }

(* The channel with a [Rebuilt] reason (D-0275): [compute] rebuilds, from a history and
   static data, the list a [because] would have kept, and [empty] must equal
   [compute () = []] (asserted under BAGUETTE_DEBUG by [Store.check_agreement]). *)
let because_rebuilt ~concludes ~empty compute justification =
  { reason = Rebuilt { compute; empty }; justification; concludes }
