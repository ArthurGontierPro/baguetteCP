(* Writing the .pbp proof file.

   This module owns the constraint-id counter. The rule is: an id you receive is an id
   you are responsible for deleting (invariant I-X2). OCaml cannot enforce that
   statically, so [audit] mode tracks live ids and asserts the set is empty at
   [conclusion]. Enable with BAGUETTE_PROOF_AUDIT=1.

   What the audit set contains: the ids handed back by rule emission. The model
   constraints loaded by [f] are *not* in it. ARCHITECTURE section 6 words the
   obligation as "an id you received is an id you are responsible for deleting", and
   nobody receives a model-constraint id -- they are fixed by the .opb. Deleting them
   would be legal but pointless. [model_ids] still lists them, for a caller that does want
   to retire them.

   This module emits ONE format: VeriPB 3.0, checked against veripb 3.0.2, the sole
   checker of record. D-0046 removed format 2.0 and the BAGUETTE_PROOF_FORMAT switch;
   docs/PROOF-FORMAT.md section 2a is the rule contract, and its section 2 survives
   only as the historical record of what 2.0 did. Every syntax note below was found by
   running the checker, not by reading a spec:
     - every rule ends in [;]; [rup] already does and must not get a second.
     - comments are [%]; [*] is refused outright.
     - [red]'s witness follows a [:], before the terminator.
     - VeriPB 3.0 has no `#` (set level) and no `w` (wipe level) command. The level
       stack the 2.0 format had is now this module's: [set_level] records the level
       and leaves a `% level l` comment, and [wipe_level] imitates `w l` with explicit
       deletions computed from the tags it keeps (D-0024).
     - constraints carry [@label]s and are cited by name, never by number.

   A [Pol.t] is walked down its left spine in constant stack ([Pol.write_with],
   [Pol.tokens]): [Pol.sum] builds one [Add] per operand, and a `pol` can have millions
   (D-0197: recursing once per term overflowed the stack on a 32-million-term PB row of
   the ATSP instances). The mutation knob's walks (test/unit/mutation.ml, D-0296) still
   recurse; they run on the test models only.

   Every line the search writes is assembled in ONE [Text.t] ([t.buf]) and handed to
   the channel in one call (M20-pernode-T5, D-0209). Integers ([Text.int]) and literal
   names ([Text.lit]) are written into its bytes in place, with no [Printf], no
   intermediate string and no closure per reference; a literal's owner prefix
   ("x_ge_") is rendered once per variable and cached in [Text]. The bytes are the ones
   [Printf], [Lit.to_string] and [string_of_int] wrote, pinned by test_proof.ml's
   reference tests. Lines are NOT held back and flushed in blocks: the channel's own
   buffer is the block, and a line kept in [t.buf] past its rule would be lost by any
   caller that closes the channel without [conclusion] (bin/main.ml's [Fun.protect]
   when the search raises, test_justify.ml's [emitted] and the other helpers that read
   the file back) or exits on SIGTERM, so the file would depend on how the run ended.
   The rare rules (`red`, `delc`, `core`, `output`, the conclusion, comments) still go
   through [line]'s format: they are a handful per run.

   THE SOLUTION-ONLY PROOF OF A SAT ANSWER (D-0313). `conclusion SAT` rests on the logged
   solution alone: the checker tests the `sol` line against the rows of the .opb, and no
   line the search derived before it is read for that. So a host may ask, with
   [solution_only], that a [Sat] conclusion CUT the file back to the end of its header
   (the version line and `f`) before `sol` is written. The proof is then five lines, of
   megabytes where the search's lines were gigabytes, and it is still a judgement: a `sol`
   that falsifies a row is refused ("The given assignment falsifies the constraint").
   The search cannot know beforehand that it will end on a solution, and a refutation or a
   bound needs every line, so the lines are written as always and dropped at the end; the
   cut is one ftruncate, which costs nothing next to having written them. Nothing but
   [conclusion (Sat _)] cuts: UNSAT, BOUNDS, NONE and a stopped run keep the whole page.
   The cut needs a file descriptor, which this library does not have (it does not link
   `unix`), so the host passes the truncation. Off unless asked: a writer from [create]
   writes the full proof, which is what the unit tests read. bin/main.ml asks for it by
   default and BAGUETTE_SAT_PROOF=full does not. *)

type cid = int

(* The writer's tables are keyed by a constraint id, an [int]. Ids are dense and handed
   out in order, so the identity is a perfect hash and [Int.equal] is the equality. No
   emitted byte depends on a table's iteration order: every fold over one below is
   sorted before it is used. (The tables were polymorphic [Hashtbl]s until
   M11-complexity-T5, D-0145, the profiled pass over trace, justification and proof
   writing: every [fresh], every deletion and every lookup on a proof line went through
   the C primitives [caml_hash] and [compare_val].) *)
module Itbl = Hashtbl.Make (struct
  type t = int

  let equal = Int.equal
  let hash x = x land max_int
end)

(* The keys of the trace-line pool (BAGUETTE_TRACE_REUSE, D-0386): a clause's fingerprint
   ([Justify.reuse_key]: its literal count and two 63-bit hashes of its packed literals,
   sorted), compared and hashed by value. *)
module Ktbl = Hashtbl.Make (struct
  type t = int array

  let equal (a : int array) (b : int array) =
    let n = Array.length a in
    n = Array.length b
    &&
    let rec go i =
      i >= n || (Array.unsafe_get a i = Array.unsafe_get b i && go (i + 1))
    in
    go 0

  (* A key is [Justify.reuse_key]'s [| n; h1; h2 |], whose [h1] is already a 63-bit mix
     of every literal, so it is the hash (D-0391); the fold over the array, a closure and a
     reference per call, stays for any other shape. The table is asked [find_opt],
     [replace], [length] and [filter_map_inplace] only, whose answers do not depend on
     where an entry sits, so no byte moves. *)
  let hash (a : int array) =
    if Array.length a = 3 then Array.unsafe_get a 1 land max_int
    else
      let h = ref (Array.length a) in
      Array.iter (fun x -> h := (!h * 31) + x) a;
      !h land max_int
end)

(* ---------------------------------------------------------------------------
   Cutting-planes expressions, reverse Polish.
   --------------------------------------------------------------------------- *)

module Pol = struct
  type t =
    | Id of cid
    | Axiom of Lit.t (* the literal axiom  l >= 0 *)
    | Add of t * t
    | Mul of t * int
    | Div of t * int
    | Sat of t
    | Weaken of t * Lit.pbvar

  let id c = Id c
  let axiom l = Axiom l
  let add a b = Add (a, b)

  let mul a k =
    if k < 1 then invalid_arg "Pol.mul: multiplier must be >= 1"
    else if k = 1 then a
    else Mul (a, k)

  let div a k = if k < 1 then invalid_arg "Pol.div: divisor must be >= 1" else Div (a, k)
  let saturate a = Sat a

  (* VeriPB's weakening step ignores the sign of its argument, so it takes the
     variable, not a literal: [c x w] drops x's term and its coefficient from the
     degree. *)
  let weaken a v = Weaken (a, v)

  let sum = function
    | [] -> invalid_arg "Pol.sum: empty"
    | x :: rest -> List.fold_left add x rest

  (* sum of  a_i * c_i,  the shape almost every linear justification has. *)
  let lin_comb = function
    | [] -> invalid_arg "Pol.lin_comb: empty"
    | (k, c) :: rest ->
        List.fold_left (fun acc (k, c) -> add acc (mul (id c) k)) (mul (id c) k) rest

  (* [write_with b cite p] writes [p] in reverse Polish into [b] and returns the number
     of tokens it wrote, which is [tokens p]: the writer counts while it writes instead
     of walking the tree twice.

     Constraint references are rendered as labels, never as bare integers: VeriPB 3.0
     lets a `pol` name its operands (`pol @c7 @c9 +`), which is the whole point of
     D-0023 (adopting 3.0) -- an id our counter got wrong is then a hard "label not
     assigned" error rather than a silently different constraint. [cite] is [None] on
     the writer's own path, where a reference is "@c" and its decimal written in place
     with no closure called, and [Some f] where a caller renders references its own way
     ([to_string_cited]). One walker for both, so the two cannot disagree. The
     positional rendering went with format 2.0 (D-0046); there is no unlabelled `pol`
     any more.

     The LEFT SPINE is walked by a loop, not by recursion. [sum] and [lin_comb] build
     left-deep trees, one [Add] per operand, so a `pol` of n operands is a spine n deep,
     and a recursion down it is n stack frames: a PB conflict row lifted onto the ladder
     of a variable 22 million values wide is that many operands (2021_ATSP, D-0197).
     [spine] collects the operators from the leaf up; the right operand of an [Add],
     which [sum] keeps small, is still written by recursion. Same bytes in the same
     order: the leftmost leaf, then each operator with its right operand, innermost
     first, which is reverse Polish.

     Integers and literal names go straight into the line's bytes ([Text.int],
     [Text.lit]), with no [Printf] "%d" interpreted per operator (M11-complexity-T5,
     D-0145) and no intermediate [Buffer.t] (M20-pernode-T5, D-0209). *)
  (* D-0384: [spine] and [walk] are functions of their own rather than closures over [b]
     and [cite], so a call allocates no closure, and [walk] writes the two right operands
     [sum] and [lin_comb] build, a reference and a reference times a coefficient, in
     place: the bytes and the token count [write_with] gives them by recursion ("@c<id>",
     1 token; "@c<id> <k> *", 3 tokens). A `pol` of hundreds of thousands of operands
     (2026_tdtsp's element derivations) spent half of its proved node in this walk. *)
  let cite_into (b : Text.t) cite c =
    match cite with
    | None ->
        Text.string b "@c";
        Text.int b c
    | Some f -> Text.string b (f c)

  let rec spine ops = function
    | (Id _ | Axiom _) as leaf -> (leaf, ops)
    | (Add (a, _) | Mul (a, _) | Div (a, _) | Sat a | Weaken (a, _)) as op ->
        spine (op :: ops) a

  let rec write_with (b : Text.t) cite p =
    let leaf, ops = spine [] p in
    (match leaf with
    | Id c -> cite_into b cite c
    | Axiom l -> Text.lit b l
    | _ -> assert false);
    walk b cite 1 ops

  and walk b cite n = function
    | [] -> n
    | Add (_, Id c) :: ops ->
        Text.char b ' ';
        cite_into b cite c;
        Text.string b " +";
        walk b cite (n + 2) ops
    | Add (_, Mul (Id c, k)) :: ops ->
        Text.char b ' ';
        cite_into b cite c;
        Text.char b ' ';
        Text.int b k;
        Text.string b " * +";
        walk b cite (n + 4) ops
    | Add (_, c) :: ops ->
        Text.char b ' ';
        let k = write_with b cite c in
        Text.string b " +";
        walk b cite (n + k + 1) ops
    | Mul (_, k) :: ops ->
        Text.char b ' ';
        Text.int b k;
        Text.string b " *";
        walk b cite (n + 2) ops
    | Div (_, k) :: ops ->
        Text.char b ' ';
        Text.int b k;
        Text.string b " d";
        walk b cite (n + 2) ops
    | Sat _ :: ops ->
        Text.string b " s";
        walk b cite (n + 1) ops
    | Weaken (_, v) :: ops ->
        Text.char b ' ';
        Text.var b v;
        Text.string b " w";
        walk b cite (n + 2) ops
    | (Id _ | Axiom _) :: _ -> assert false

  (* The writer's own path: every reference "@c<id>", [Opb.label_of]'s bytes. *)
  let write_labelled b p = write_with b None p

  let to_string_cited ~cite p =
    let b = Text.create 64 in
    ignore (write_with b (Some cite) p : int);
    Text.contents b

  (* How many tokens the rendered expression carries: one per operand or operator, so
     the word count of [to_string_cited]'s output. This is what [--stats] reports per
     `pol` (M8-bits-encoding-T5, D-0131, which writes the order arm's ladder walks as
     `rup` and keeps `pol` only where unit propagation cannot close a line). D-0127
     measured, on VeriPB 3.0.2, that every
     `+` into an accumulator of Theta(w) terms costs Theta(w), so a `pol` of Theta(w)
     tokens is the shape whose check time grows faster than its byte count, and the
     count is the number to watch rather than the line's length. *)
  (* Tail-recursive down the left spine, as [write_with] is and for its reason
     (D-0197). *)
  let tokens p =
    let rec go acc = function
      | Id _ | Axiom _ -> acc + 1
      | Add (a, b) -> go (acc + go 0 b + 1) a
      | Mul (a, _) | Div (a, _) | Weaken (a, _) -> go (acc + 2) a
      | Sat a -> go (acc + 1) a
    in
    go 0 p
end

(* ---------------------------------------------------------------------------
   The format this writer emits.

   VeriPB 3.0, and only 3.0. D-0023 adopted 3.0 and the Rust checker of record, M1-T19
   and D-0025 made 3.0 the default, and D-0046 removed format 2.0. The shape of the
   grammar, kept here because every one of these is a thing the writer does differently
   from the 2.0 this project used to emit, and the reasoning for each survives in
   docs/PROOF-FORMAT.md section 2a and D-0023/24:

     - every rule is terminated by `;`
     - comments are `%`; `*` is refused outright
     - `#` (set level) and `w` (wipe level) DO NOT EXIST in 3.0. This project's
       backtracking retires a branch's lines by proof level (D-0008), and that level
       stack is no longer the checker's, so the writer keeps the tags itself and
       imitates `w` with explicit deletions ([set_level], [wipe_level], D-0024).
     - `red`'s witness follows a `:`, before the terminator
     - `delc` takes its constraint reference directly, with no `id` keyword
     - constraints carry `@name` labels and are cited by name, never by number.
   --------------------------------------------------------------------------- *)

let proof_version = "3.0"

(* ---------------------------------------------------------------------------
   The writer.
   --------------------------------------------------------------------------- *)

(* ---------------------------------------------------------------------------
   The test hook: one deliberately wrong step, for the mutation gate (M1-T26).

   The mutation gate shows that a derivation is load-bearing: corrupt one step and the
   checker must reject. The corruptions are typed and applied to the derivation as it is
   emitted (a knob names a kind and the [~origin] of the rule it corrupts); they live in
   test/unit/mutation.ml since M22-review-T9 (D-0296), and this module offers them ONE
   door, [hook]: [on_pol] may rewrite every `pol` before it is written and [on_claim]
   every [rup]/[red] claim, and [banner] is stamped on the proof.

   HOW A HOOK IS PREVENTED FROM FIRING IN A NORMAL RUN. Five things, and none of
   them is a convention:

   1. [hook] is NOT mutable. A writer's corruption status is fixed when it is
      created and there is no setter, so no code path can turn a live writer into a
      corrupting one.
   2. [create] takes no hook argument at all and always builds [None]. The only way to
      obtain a corrupting writer is [For_tests.create_hooked], which *requires* a
      [hook]: there is no default, and no way to ask for one by accident.
   3. [create_hooked] consults NO environment variable and no global. Compare
      [audit] (BAGUETTE_PROOF_AUDIT), which is deliberately switchable from outside
      the program; this deliberately is not. Nothing outside an OCaml call site can
      turn it on.
   4. Nothing in lib/ or bin/ names [create_hooked]. test/unit/test_mutation.ml
      asserts that by grepping the tree, so the day a propagator "temporarily" reaches
      for it the mutation suite goes red.
   5. Every corrupted proof says so in its own text: [header] emits an unconditional
      `DELIBERATELY CORRUPTED` comment naming the knob. A corrupted proof can
      therefore never be mistaken for a real one, by a human or by a grep. *)

type hook = {
  banner : string;  (** what the hook corrupts, written into the proof by [header] *)
  on_pol : citable:(unit -> cid list) -> origin:(unit -> string) -> Pol.t -> Pol.t;
      (** [citable] is the ids a step may cite: the model rows and the live derived ids *)
  on_claim : origin:(unit -> string) -> Opb.constr -> Opb.constr;
}

(* [origin] is rendered on demand (M11-complexity-T5, D-0145). The
   audit keeps one entry per live id, and reads [origin] only to name a leaked id in
   [audit_report]; the mutation knob and [--stats]'s widest `pol` are its other two
   readers, and neither runs on a normal line. Building every line's origin string
   eagerly was a [Printf] and a rendering of the line's literals per line, all of it
   thrown away. *)
type entry = { origin : unit -> string; level : int } [@@warning "-69"]
(* Its fields are written and never read back (the warning was silent while every
   type was exported); the objective table keeps the entry for its key. *)

(* What the audit keeps per live id ([t.live]) is its [origin] alone; [audit_report]
   reads the level from [tags], which holds it for every id the audit holds (the two
   tables gain and lose their ids at the same sites: [fresh_lazy], [wipe_level],
   [delete_many], [delete_core]). It kept an [entry] until M11-complexity-T12 (D-0166,
   what a proved run keeps alive once a line is written): 24 bytes per live id, and
   2011_black-hole_9 holds 3.37 M of them at node 40. Since D-0391 the CLI's writer keeps
   no [live] at all: the audit's set is read from [tags] (see [keep_live]), and [live]
   exists only for the origins a library writer keeps, or under BAGUETTE_DEBUG. *)

(* A RUN of consecutive ids [lo..hi] that [fresh] tagged at one level. A level's bucket
   in [by_lvl] lists its runs newest first, because a level's ids are almost always
   consecutive. It listed its ids, one cons each, until M11-complexity-T12 (D-0166):
   3.37 M live ids on 2011_black-hole_9 at node 40 cost 24 bytes each there. *)
type run = { lo : cid; mutable hi : cid }

(* What an interrupted run is entitled to conclude, in the CHECKER's units (negated for
   a maximisation). A run stopped by a signal or the heap budget ends its proof where it
   stands with the strongest conclusion it can claim (M6-T24, D-0225). The floor is the
   objective's DECLARED one, which the .opb implies by itself: nothing about the search is
   claimed. The incumbent is the value of the last `soli` line, which the checker
   recorded. *)
type stop_verdict =
  | Nothing_known
  | Floor_and_incumbent of { floor : int; incumbent : int option }

(* THE TRACE-LINE POOL (BAGUETTE_TRACE_REUSE, D-0386, D-0387; on by default since D-0387, 0 is off).

   A trace line ([Trace], through [Justify.emit_rup_clause_lazy ~reuse:true] and
   [rup_clause_reusable]) is a clause "the facts imply the claim" with no decision in it,
   so it is valid on every branch (D-0018). It is tagged with its trail entry's level and
   [wipe_level] deletes it at the backjump; the next conflict that walks the same pruning
   writes the same clause again, and the checker checks it again by unit propagation over
   its whole database. On the proofs whose check reaches the hour (D-0386 section 3) those
   REPEATS carry 34 to 96 % of the `rup` time (sdn-chain 82 %, ma-path-finding 83 and 95 %,
   carpet-cutting 96 %).

   Under the switch, [wipe_level] does not delete a pooled line: it makes it DORMANT (its
   tag becomes [dormant_tag], -1, so no later wipe reaches it, and it stays in the
   checker's database; a bit per id says which ids are pooled), and
   a later request for the same clause REVIVES it: the id comes back, retagged to the
   current level, with no line written and so nothing for the checker to check. A revived
   line is deleted or made dormant again with that level, exactly as a fresh one would be,
   so a caller sees the lifetime it always had. At most N lines are dormant; past N the
   oldest eighth is deleted, 4 096 ids a `del id` line. `on` is N = 300 000, chosen on ONE
   instance before the decisive runs (2026_sdn-chain_d30n600-7, release build, fataepyc-04):
   762 294 lines pooled and 9.6 M revivals; the solver's peak RSS 1.71 GB off, 2.39 GB at
   N = 1 000 000 (proof 0.21 GB), 2.18 GB at 300 000 (0.25 GB), 1.99 GB at 100 000
   (0.33 GB), against a proof of 1.08 GB off; the solve time unchanged (113 to 128 s
   against 121 to 146 s). SINCE D-0387 the cap is also relative to the model: at most
   min(N, max(1 000, R x the .opb's rows / 1 000)) dormant lines, R = 500
   (BAGUETTE_TRACE_REUSE_REL). A dormant line costs the checker a share of every later
   `rup`, in proportion to what it adds to a database whose bulk is the model's rows: with
   N alone, 300 000 dormant lines made peacable_queens pq_n7's check (a few thousand rows)
   six to seven times slower and lost kidney-exchange 3_20_0.40_3 at the hour (D-0386
   section 6), where the relative cap gives such models a few thousand and keeps the large
   models' revivals (D-0387: 11 of 25 answers at the hour verified within it against 1, the
   40 controls' checks 0.57 and 0.65 of main's, none lost). The dormant lines left at
   [conclusion] are deleted before it. Sound because a dormant line is a constraint the checker already
   accepted and has not deleted: citing it, or letting unit propagation use it, needs no
   new check. A clause is pooled under [Justify.reuse_key]'s fingerprint (its length and
   126 bits of hash of its literals as a set: a collision would revive a line stating
   another clause, which the checker refuses at the first line that needs this one), and
   only a line written with
   no mutation hook, by a writer that is not null. *)
type pool = {
  rkey : cid Ktbl.t;
      (* key -> the last id pooled under it; STALE once that id is deleted or live again
         (a lookup checks that the id is dormant), cleaned when stale entries dominate *)
  mutable bits : Bytes.t; (* bit [id]: [id] is pooled (live or dormant) *)
  mutable n_alive : int; (* ids whose bit is set *)
  dormant : cid Queue.t;
      (* dormant ids, oldest first; revived or deleted ones are stale *)
  mutable n_dormant : int;
  mutable n_pooled : int;
  mutable n_revived : int;
  mutable n_evicted : int;
  mutable cap : int; (* the most dormant lines; [reuse_cap] unless scaled at [header] *)
  mutable seen : int array;
      (* BAGUETTE_TRACE_REUSE_HOT: the clauses written once, direct-mapped by fingerprint *)
  mutable n_first : int; (* lines written unpooled because their clause was new *)
  mutable mx_dormant : int;
  on : bool; (* the switch for this writer: [reuse_on], unless made in [without_reuse] *)
}

(* A dormant id's tag. Levels are >= 0, so no wipe and no level test ever matches it. *)
let dormant_tag = -1

(* ON BY DEFAULT since D-0387 ([AUTONOME], its section 4's rule): unset is `on`, N = 300 000
   and the cap relative to the model (BAGUETTE_TRACE_REUSE_REL, 500 per mille);
   BAGUETTE_TRACE_REUSE=0 is the proof without the pool, D-0386's. *)
let reuse_cap =
  match Sys.getenv_opt "BAGUETTE_TRACE_REUSE" with
  | Some ("0" | "off") -> 0
  | None | Some ("" | "1" | "on") -> 300_000
  | Some v -> (
      match int_of_string_opt v with
      | Some n when n >= 0 -> n
      | _ ->
          invalid_arg
            (Printf.sprintf
               "BAGUETTE_TRACE_REUSE=%S: expected a number of dormant lines, 0 or off, 1 \
                or on (300 000)"
               v))

let reuse_on = reuse_cap > 0

(* D-0387's knobs. BAGUETTE_TRACE_REUSE_REL=R is part of the default (R = 500, `0` drops the
   relative cap); the other two are measurement knobs, unset by default. BAGUETTE_TRACE_REUSE_HOT=1: a clause is
   pooled only when it is written for the second time (the first writing records its
   fingerprint in a direct-mapped table of 2^20 slots, 8 MB, and goes as before), so the
   dormant set holds only lines that have already come back once. BAGUETTE_TRACE_REUSE_REL=R:
   the cap is min(N, max(M, R * model rows / 1 000)), R per mille of the .opb's rows and M
   BAGUETTE_TRACE_REUSE_MIN (1 000). *)
let reuse_hot = Sys.getenv_opt "BAGUETTE_TRACE_REUSE_HOT" = Some "1"

let reuse_rel =
  match Sys.getenv_opt "BAGUETTE_TRACE_REUSE_REL" with
  | None | Some "" -> Some 500
  | Some "0" -> None
  | Some v -> (
      match int_of_string_opt v with
      | Some r when r > 0 -> Some r
      | _ ->
          invalid_arg
            (Printf.sprintf
               "BAGUETTE_TRACE_REUSE_REL=%S: expected a per mille, 0 for none" v))

let reuse_min =
  match Sys.getenv_opt "BAGUETTE_TRACE_REUSE_MIN" with
  | None | Some "" -> 1000
  | Some v -> (
      match int_of_string_opt v with
      | Some n when n >= 0 -> n
      | _ ->
          invalid_arg
            (Printf.sprintf "BAGUETTE_TRACE_REUSE_MIN=%S: expected a number of lines" v))

let seen_bits = 20

(* [For_tests.without_reuse]: writers made inside it have no pool, whatever the switch says
   (test_learn.ml's lane that retires a hole line before the line resting on it: under the
   pool that line stays dormant in the checker's database, so the break it stages would not
   break). *)
let reuse_suspended = ref false

let new_pool () =
  {
    rkey = Ktbl.create (if reuse_on then 4096 else 1);
    bits = Bytes.make (if reuse_on then 1 lsl 16 else 1) '\000';
    n_alive = 0;
    dormant = Queue.create ();
    n_dormant = 0;
    n_pooled = 0;
    n_revived = 0;
    n_evicted = 0;
    cap = reuse_cap;
    seen = [||];
    n_first = 0;
    mx_dormant = 0;
    on = reuse_on && not !reuse_suspended;
  }

type t = {
  oc : out_channel;
  mutable next_id : cid;
  live : (unit -> string) Itbl.t; (* id -> what introduced it, for audit failures *)
  origins : bool;
      (* Whether [live] keeps each id's [origin] thunk ([create ~origins], true unless the
         host says otherwise) or the constant [origin_not_kept] (D-0391). Only
         [audit_report] reads a kept origin, to name a leaked id; the KEYS of [live] are
         the audit and are kept either way, so [is_live], [live_ids] and the conclusion's
         sweep are the same. A thunk closes over what its caller rendered the line from (a
         trace line's claim, a justification's literals) and the audit holds it for as long
         as the line is live, which is every level-0 line for the whole run: on the answers
         series D-0389 lost with the proof, that was memory the minor collector promoted
         and the major one marked at every cycle, for a string nothing reads unless the
         audit fails. bin/main.ml drops them; BAGUETTE_PROOF_AUDIT_ORIGINS=1 keeps them. *)
  keep_live : bool;
      (* Whether [live] is kept at all (D-0391): under the audit, when the origins are
         kept or under BAGUETTE_DEBUG. THE AUDIT'S SET IS READ FROM [tags]: under the
         audit an id is live exactly when it is tagged and not one of the [objective] ids
         [improving] handed back. [fresh_lazy] puts an id in both tables, [improving]
         takes its id out of the live set at once and files it in [objective] (which
         nothing empties), [wipe_level], [delete_many] and [delete_core] take an id out of
         both, [fall_asleep] and [retag] change its tag and not its presence. So
         [is_live], [live_ids] and [check_audit] answer from [tags] and [objective], and
         the CLI's writer keeps no table of its own per live line, a bucket and a slot
         fewer per line on top of the origins. When [live] is kept, every answer is
         checked against it. *)
  mutable model : Bytes.t;
      (* The ids fixed by the .opb, not an obligation: byte [i] is ['\001'] while model
         row [i] has not been forgotten. Filled under [audit] only, by [header]. A byte
         per row, not a hash table: it held one bucket of four words and a slot per
         model row, 40 bytes a row of every model with the proof on (the case split of
         int_times posts six rows per value of its case variable), and nothing but
         [model_ids] reads it (D-0276, M21-memory-T3). *)
  objective : entry Itbl.t;
      (* The objective-improving constraints `soli` handed back (branch and bound,
         M5-T1). Not an
         obligation either, and for a sharper reason than [model]'s -- these are ids we
         DID receive, and deleting one is an unchecked deletion that weakens the
         checker's guarantee over the conclusion that follows it. See [improving]. *)
  tags : int Itbl.t;
      (* Always on, rather than under [audit]: the level each live derived id was
         tagged with. VeriPB 3.0 has no level stack -- the 2.0 checker kept this and its
         `w` command consulted it (D-0024) -- so [wipe_level] imitates `w l` from this
         table. It is a mirror of checker state (invariant I-X3: proof state mirrors
         solver state) and stopped being optional the moment the checker stopped holding
         it. *)
  mutable by_lvl : run list array;
      (* The ids [fresh] tagged at each level, as runs of consecutive ids newest first
         (see [run]), indexed by level, so [wipe_level l] walks levels >= l only instead
         of folding all of [tags] (M6-T17 measured that fold, with Justify's, at 2 to
         2.5 % of mario). An id deleted by other means stays in its bucket; [wipe_level]
         skips it by looking it up in [tags], which is the authority. Read out from each
         run's [hi] down to its [lo], a bucket lists exactly the ids, in exactly the
         order, that the list of ids it replaced did (M11-complexity-T12, D-0166).

         Bucket 0 is never filled (M11-complexity-T5, D-0145). [wipe_level] refuses
         level 0, so nothing ever read it, and it held every id ever minted at level 0
         (the learned constraints, the permanent trace lines) for the whole run. A
         level-0 id is retired only by an explicit deletion, which reads [tags]. *)
  mutable by_hi : int; (* no bucket above this index is non-empty *)
  audit : bool;
  null : bool;
      (* A NULL writer, for `--no-proof` (M9-no-proof-T2; D-0126 made solving without a
         proof a mode of its own, as a measurement instrument): every rule below mints
         its id through
         [fresh] and writes nothing -- no line, no level comment, no deletion, no
         conclusion -- and [fresh] itself keeps no tag, no bucket and no audit entry.
         Built by [create ~null:true] for `--no-proof`, over a channel nobody reads
         (bin/main.ml opens [Filename.null]). The ids it hands back are DISTINCT and
         nothing else: a caller keyed by id (the retention database, the sweeps) sees the
         same shape it sees in a proved run, and the one counter that must agree with the
         proved run to the number -- the direct-encoding ids [Encoding.start_proof]
         mints -- does, because [header] and [fresh] count the same way. Everything past
         [start_proof] is a proof-only id that no [Explanation] carries. *)
  comments : bool;
  mutable level : int;
  mutable finished : bool;
  mutable busy : int;
      (* > 0 while a line is going to the channel, or inside [guarded] (M6-T24).
         A signal handler must not write then; [when_idle] is how it waits. *)
  mutable on_idle : (unit -> unit) option;
      (* M6-T24: what [when_idle] was asked to run as soon as [busy] is back to 0. *)
  mutable stop_verdict : unit -> stop_verdict;
      (* M6-T24: what [conclude_interrupted] claims. [Nothing_known] until an
         optimisation search says otherwise ([set_stop_verdict]). *)
  mutable header_end : int;
      (* D-0313: the byte after the `f` line, where a solution-only proof resumes. -1
         before [header], and for good when the header is an --e2e prefix: that proof is
         checked against another .opb through the prefix, so it is never cut. *)
  mutable sat_truncate : (int -> bool) option;
      (* D-0313: [Some cut] when the host asked for the solution-only proof of a SAT
         answer ([solution_only]). [cut n] shortens the file under [oc] to [n] bytes and
         says whether it could. *)
  mutable n_model : int;
      (* how many constraints [f] loaded, so ids 1..n_model are the model rows. Kept
         because the mutation knob [Swap_citation] needs the live set and the model rows
         are the half of it that no table holds; [model] is populated only under
         [audit]. *)
  hook : hook option;
      (* NOT mutable, and [create] always sets it to [None]: see the block comment on
         [type hook] for why every one of those two words matters. *)
  mutable n_pol : int;
  mutable n_rup : int;
  mutable pol_tokens : int;
  mutable pol_tokens_max : int;
  mutable pol_widest : unit -> string;
      (* The SHAPE counters (M8-bits-encoding-T5, D-0131), read back by [shape_stats] for
         bin/main.ml's [--stats]. How many `pol` and `rup` lines this writer put on the
         page, the tokens over every `pol` ([Pol.tokens]), the widest single `pol` and the
         [~origin] that wrote it -- so a Theta(w)-token `pol` is visible by name, not only
         as a slow check. Counted on what is written, after the mutation knob. *)
  pool : pool;
      (* The trace-line pool (BAGUETTE_TRACE_REUSE, D-0386); empty and untouched when the
         switch is off. *)
  buf : Text.t;
      (* The line being written (M11-complexity-T5, D-0145). A rule
         is assembled here and handed to the channel in ONE call ([put_line]), instead
         of a [Printf] format with "\n" appended per line, a string per piece and about
         four copies of a `pol`. In OCaml 5 every write to a channel takes the channel's
         lock, so one call per line is also the cheapest way to write it (D-0143). A
         [Text.t], so integers and names are written in place (D-0209). *)
}

let audit_enabled () =
  match Sys.getenv_opt "BAGUETTE_PROOF_AUDIT" with Some "1" -> true | _ -> false

(* BAGUETTE_DEBUG, read here because [fresh_check] below is defined after [create]. *)
let live_debug =
  match Sys.getenv_opt "BAGUETTE_DEBUG" with
  | Some ("1" | "true" | "yes" | "on") -> true
  | _ -> false

(* What [live] holds for an id under [create ~origins:false] (D-0391): one constant. *)
let origin_not_kept () =
  "(origin not kept; BAGUETTE_PROOF_AUDIT_ORIGINS=1 keeps every live id's origin)"

let create ?(comments = false) ?audit ?(null = false) ?(origins = true) oc =
  let audit = match audit with Some b -> b | None -> audit_enabled () in
  (* A null writer audits nothing, whatever the environment asked for --
     there is no page for I-X2 to be a statement about. *)
  let audit = audit && not null in
  {
    oc;
    next_id = 0;
    live = Itbl.create 256;
    origins;
    keep_live = audit && (origins || live_debug);
    model = Bytes.empty;
    objective = Itbl.create 8;
    tags = Itbl.create 256;
    by_lvl = Array.make 16 [];
    by_hi = -1;
    audit;
    null;
    comments;
    level = 0;
    finished = false;
    busy = 0;
    on_idle = None;
    stop_verdict = (fun () -> Nothing_known);
    header_end = -1;
    sat_truncate = None;
    n_model = 0;
    hook = None;
    n_pol = 0;
    n_rup = 0;
    pol_tokens = 0;
    pol_tokens_max = 0;
    pol_widest = (fun () -> "");
    pool = new_pool ();
    buf = Text.create 256;
  }

(* A writer whose steps go through [hook], for the mutation gate. Off is not a setting
   here: a normal writer comes from [create] and cannot become this one. Read the block
   comment on [type hook] before calling it, and do not call it from lib/ or bin/ --
   test_mutation.ml checks that nothing there does. *)
let create_hooked ?comments ?audit ~hook oc =
  { (create ?comments ?audit oc) with hook = Some hook }

(* How a constraint is referred to. Every constraint -- model rows included, via
   Opb.label_of -- carries the label `@c<id>`, so nothing in an emitted proof is a bare
   integer. *)
let cite _t id = Opb.label_of id
let cite_all t ids = String.concat " " (List.map (cite t) ids)
let auditing t = t.audit

(* Is this the null writer (`--no-proof`)? [Justify] and [Trace] ask at the entry of
   their emitting functions and return before forcing or rendering anything. *)
let is_null t = t.null
let last_id t = t.next_id

(* The shape counters, as a value (M8-bits-encoding-T5, D-0131). [pol_widest] is the
   [~origin] of the `pol` with the most tokens, "" when none was written. *)
type shape_stats = {
  n_pol : int;
  n_rup : int;
  pol_tokens : int;
  pol_tokens_max : int;
  pol_widest : string;
}

let shape_stats (t : t) : shape_stats =
  {
    n_pol = t.n_pol;
    n_rup = t.n_rup;
    pol_tokens = t.pol_tokens;
    pol_tokens_max = t.pol_tokens_max;
    pol_widest = t.pol_widest ();
  }

(* The audit's set, from [tags] and [objective] (see [keep_live]); checked against [live]
   when it is kept. *)
let live_ids t =
  if not t.audit then []
  else
    let ids =
      Itbl.fold
        (fun id _ acc -> if Itbl.mem t.objective id then acc else id :: acc)
        t.tags []
      |> List.sort Int.compare
    in
    if t.keep_live then
      if
        not
          (List.equal Int.equal ids
             (Itbl.fold (fun id _ acc -> id :: acc) t.live [] |> List.sort Int.compare))
      then failwith "invariant violated: D-0391: the audit's set read from the tags";
    ids

let live_count t = List.length (live_ids t)

(* The ids [improving] handed back, which are discharged by the conclusion and
   never deleted. Exposed so a test can assert they are still on the page rather than
   inferring it from the absence of a `del`. *)
let objective_ids t =
  Itbl.fold (fun id _ acc -> id :: acc) t.objective [] |> List.sort Int.compare

let is_live t id =
  let r = t.audit && Itbl.mem t.tags id && not (Itbl.mem t.objective id) in
  if t.keep_live && r <> Itbl.mem t.live id then
    failwith "invariant violated: D-0391: is_live read from the tags";
  r

(* The proof is append-only and is never rewound (invariant I-X4: backtracking in the
   solver becomes deletion in the proof, never a rewind); once [conclusion]
   has run, nothing more may be written to it. *)
let is_finished t = t.finished

(* ------------------------------------------- the emission clock (M1-T47)
   Accounting for the time this module spends WRITING, so that solve time can be split
   into propagation and proof emission.

   bin/main.ml can only bracket [Search.solve], and every emission point is below it,
   so its [search] phase is propagation, search and .pbp emission fused (M1-T35 split
   the CLI's run into phases and found this). No row of bench/ could support
   "propagation costs X". This is the hook that separates them.

   WHAT IS ACCUMULATED, exactly, because a column that looks authoritative and is not
   is worse than no column:

     * Every write this module makes to [t.oc] while a run is in progress: [line]
       (the rare rules, through [rule] or directly where the body already carries its
       own `;`), [comment], [always_comment], [write_buf] (behind [put_line] and
       [put_comment]: every rule on the search's path and every `% level l` marker),
       and the [flush] in [conclusion]. All of them are instrumented. The one write
       that is not is [copy_file], the `--e2e` prefix copied once before the search.
     * NOT the building of a rule's body. [rule t (Printf.sprintf ...)],
       [Pol.to_string_cited], [Opb.constr_to_string], [lits_to_string], and the filling
       of [t.buf] before [write_buf], all run before the write is entered, and are not
       in this number. So this is a LOWER bound on emission cost, and
       search-minus-emission is an UPPER bound on propagation. Both are labelled that
       way wherever they are printed.

   WHY [kfprintf] AND NOT A TIMER AROUND THE BODY. [Printf.fprintf oc fmt] returns a
   closure that consumes the format's remaining arguments; the output happens as they
   are applied, i.e. AFTER [line t fmt] has returned. A [let t0 = now () in ... ; r]
   wrapper around the body therefore times the format set-up and nothing else -- it
   reads as a plausible small number and is measuring the wrong thing. Measured here
   before this was written: on width_sat_depth the naive wrapper reports 39 us against
   this one's 286 us. [kfprintf]'s continuation runs after the last argument has been
   printed, which is the only place the end of a line can be observed.

   WHY IT IS OFF BY DEFAULT. [Sys.time] costs ~0.72 us per read on this machine
   (measured, see bench/README.md section 3b) because CLOCK_PROCESS_CPUTIME_ID is a
   real syscall, not a vDSO read. Two reads per emitted line is ~1.4 us per line of
   instrument on top of the thing being measured, which on a 545-line proof is most
   of a millisecond. That is far too much to carry in a normal run, so the gate is a
   single bool dereference (~1.6 ns, measured) and the CLI closes it only under
   --time. The overhead that remains INSIDE a --time run is real and is published
   rather than hidden: [emitted_lines] is counted whether or not the clock is on, so
   the correction is always computable. *)

let emit_clock = ref false
let emit_us = ref 0
let emit_lines = ref 0

(* CPU microseconds, the same clock and rounding bin/main.ml's Timing uses, so that
   the two numbers can be subtracted. *)
let emit_now () = int_of_float ((Sys.time () *. 1_000_000.) +. 0.5)

(* Turn the per-line clock on. The CLI does this under --time and nothing else does;
   a normal run pays one dereference per line and no syscall. *)
let time_emission = emit_clock

(* CPU microseconds spent inside the writer's own output calls since the process
   started. Cumulative and process-wide rather than per-writer: a caller brackets the
   region it cares about by differencing two reads. Reads 0 while the clock is off,
   which is why [emitted_lines] exists beside it. *)
let emitted_us () = !emit_us

(* Lines actually written -- rules, level markers, comments that were not suppressed.
   Counted unconditionally, so it is a witness that the accumulator was reached even
   in a run with the clock off, and so that the instrument's own cost
   ([emitted_lines] x one clock read) can be subtracted from [emitted_us]. *)
let emitted_lines () = !emit_lines

(* ------------------------- interruption (M6-T24, D-0225) -------------------
   (M6-T24: a signal or the heap budget closes the proof where it stands.)

   A run can be stopped from outside (a signal, the heap budget) at an arbitrary
   point, and the proof it has written is still a valid prefix: every line on the page
   was accepted on its own. So it can be ENDED there, with the three final lines, as
   soon as no line is half written. That last condition is all this section is about.

   [busy] counts the writes in progress. It is raised around each line's output to the
   channel -- and not around the building of a line in [t.buf], which touches no
   channel: a line abandoned there was never on the page. [when_idle t f] runs [f] now
   if nothing is being written, and otherwise as soon as the line in progress is out.

   An exception out of a write leaves [busy] raised for good, on purpose: a line may be
   half on the channel, so no later line could be read and [when_idle] must never run. *)

let enter t = t.busy <- t.busy + 1

let leave t =
  t.busy <- t.busy - 1;
  if t.busy = 0 then
    match t.on_idle with
    | None -> ()
    | Some f ->
        t.on_idle <- None;
        f ()

let when_idle t f = if t.busy = 0 then f () else t.on_idle <- Some f

(* True when no write is in progress: what a handler that cannot wait asks (an
   [Out_of_memory] caught at the top level has no later point to defer to). *)
let idle t = t.busy = 0

(* [f ()] with the interruption deferred to its end. For a step whose two halves must
   both happen: printing an improving solution and logging it ([Search.record_improving]),
   or the three lines of a conclusion. If [f] raises, whatever was waiting keeps
   waiting: the exception is the caller's business. *)
let guarded t f =
  enter t;
  match f () with
  | v ->
      leave t;
      v
  | exception e ->
      t.busy <- t.busy - 1;
      raise e

let line t fmt =
  if t.finished then invalid_arg "Writer: the proof has already ended";
  (* The null writer consumes the format and writes nothing, and
     [emit_lines] stays where it was, so --time's `emitln` reads 0. *)
  if t.null then Printf.ifprintf t.oc (fmt ^^ "\n")
  else
    let t0 = if !emit_clock then emit_now () else 0 in
    enter t;
    Printf.kfprintf
      (fun _ ->
        incr emit_lines;
        if !emit_clock then emit_us := !emit_us + (emit_now () - t0);
        leave t)
      t.oc (fmt ^^ "\n")

(* Every rule on the search's path is assembled in one buffer and written in one call,
   without a format's interpretation (M11-complexity-T5, D-0145). The first step was
   [rup], nearly every line a search writes (1.29 M of QR48's 1.40 M), written as a
   list of pieces straight to the channel (M6-T22, D-0138, the per-node cost on the
   XOR-heavy codes models). *)

(* The line in [t.buf], cleared and ready to be filled; then
   [put_line] (a rule: refused once the proof has ended) or [put_comment] (a level
   marker: never refused, as [always_comment] never was) ends it with "\n" and writes it
   in one call, with [line]'s accounting. A buffer that one huge line grew past
   [buf_keep] is given back, as [Opb.output_row]'s is. *)
let buf_keep = 1 lsl 20

let line_buf t =
  Text.clear t.buf;
  t.buf

let write_buf t =
  let b = t.buf in
  Text.char b '\n';
  (* --time-limit before the search (D-0263): BEFORE [enter], so a stop here abandons a
     line that never reached the channel and leaves the writer idle, which is what
     [conclude_interrupted] asks. Disarmed during the search, where the test of [armed]
     here, inline, is all a line pays: the call cost 0.13 % of handball12's instructions
     with the proof (D-0263 section 5). *)
  (match !Deadline.armed with None -> () | Some _ -> Deadline.tick (Text.length b));
  enter t;
  (if not !emit_clock then (
     incr emit_lines;
     Text.output t.oc b)
   else
     let t0 = emit_now () in
     Text.output t.oc b;
     incr emit_lines;
     emit_us := !emit_us + (emit_now () - t0));
  Text.shrink b ~keep:buf_keep;
  leave t

let put_line t =
  if t.finished then invalid_arg "Writer: the proof has already ended";
  if not t.null then write_buf t

let put_comment t = if not t.null then write_buf t

(* "@c<id> ", the label a rule that yields [id] is prefixed with ([label_for]). *)
let add_label b id =
  Text.string b "@c";
  Text.int b id;
  Text.char b ' '

(* "@c<id>", a citation ([cite]). *)
let add_cite b id =
  Text.string b "@c";
  Text.int b id

(* [lits_to_string lits] appended to [b]: the literals separated by one space.

   Each literal is written without building its string (M16-file-review-T4, D-0192,
   the file-by-file review of the proof side),
   and its owner's name is not scanned again per literal. A `sol`/`soli` line lists
   every literal of every variable (Encoding.assignment_lits): 2014_openshop_gp10-4
   spent a third of its search writing them, one string allocated and one name scanned
   per literal. Since D-0209 the literal is [Text.lit], whose owner prefix is rendered
   once per variable for the whole run rather than once per run of one variable. *)
let add_lits b lits =
  List.iteri
    (fun i (l : Lit.t) ->
      if i > 0 then Text.char b ' ';
      Text.lit b l)
    lits

(* [Opb.constr_body c] appended to [b], byte for byte: per term the signed coefficient
   ("+" for a >= 0, as "%+d" writes it), the literal and a space, then the relation and
   the degree. Each literal is [Text.lit], [Lit.to_string]'s bytes from its owner's
   cached prefix (D-0209). *)
let add_constr_body b (c : Opb.constr) =
  let rec terms = function
    | [] -> ()
    | (a, l) :: rest ->
        if a >= 0 then Text.char b '+';
        Text.int b a;
        Text.char b ' ';
        Text.lit b l;
        Text.char b ' ';
        terms rest
  in
  terms c.Opb.terms;
  Text.string b (match c.Opb.rel with Opb.Ge -> ">= " | Opb.Eq -> "= ");
  Text.int b c.Opb.rhs

(* A rule, terminated by `;`. Rules whose body already carries one -- [rup] and the
   OPB constraint rendering it uses -- go through [line] directly: a second `;` is a
   syntax error. *)
let rule t body = line t "%s ;" body

(* The label a rule that YIELDS an id is prefixed with, so later rules can cite it by
   name. [sol] must not get one: VeriPB 3.0 says in as many words that "the rule `sol`
   cannot be prefixed with a label", and it is right -- it yields nothing to name. *)
let label_for _t id = Opb.label_of id ^ " "

(* Comments are [%]; [*] is refused outright ("Expected a top level rule name"), and
   [#] is not a comment either -- it introduces a proofgoal id. *)

(* Both arms are timed, and only the arm that writes is counted. A suppressed comment
   still walks its format -- [ifprintf] is not free -- and that cost is incurred
   because the proof machinery is there, so it belongs in the emission number; but it
   puts no line in the file, so it must not inflate [emitted_lines], which is what the
   instrument's own overhead is computed from. The consequence, stated rather than left
   to be found: a suppressed comment costs two clock reads that [emitted_lines] does not
   account for, so the reported overhead under-states itself by that much. Zero on every
   model in the suite -- the only callers of [comment] are three lazy direct-encoding
   paths in Encoding that nothing but test/unit/test_proof.ml reaches -- and it would
   take a caller emitting far more suppressed comments than rules to matter. *)
let comment t fmt =
  if t.null then Printf.ifprintf t.oc ("%% " ^^ fmt ^^ "\n")
  else if not t.comments then
    if not !emit_clock then Printf.ifprintf t.oc ("%% " ^^ fmt ^^ "\n")
    else
      let t0 = emit_now () in
      Printf.ikfprintf
        (fun _ -> emit_us := !emit_us + (emit_now () - t0))
        t.oc
        ("%% " ^^ fmt ^^ "\n")
  else
    let t0 = if !emit_clock then emit_now () else 0 in
    enter t;
    Printf.kfprintf
      (fun _ ->
        incr emit_lines;
        if !emit_clock then emit_us := !emit_us + (emit_now () - t0);
        leave t)
      t.oc
      ("%% " ^^ fmt ^^ "\n")

(* A comment that is emitted whether or not --proof-comments is on. Used for the
   few markers that make a proof navigable at all -- and for the level markers
   themselves ([set_level]), which is why this bypass of [line] is not a detail: on a
   model with 196 decisions it is 196 of the proof's lines. *)
let always_comment t fmt =
  if t.null then Printf.ifprintf t.oc ("%% " ^^ fmt ^^ "\n")
  else
    let t0 = if !emit_clock then emit_now () else 0 in
    enter t;
    Printf.kfprintf
      (fun _ ->
        incr emit_lines;
        if !emit_clock then emit_us := !emit_us + (emit_now () - t0);
        leave t)
      t.oc
      ("%% " ^^ fmt ^^ "\n")

(* BAGUETTE_DEBUG, read here ([proof] cannot see [Baguette_core.Debug]): [fresh_lazy] then
   checks that a new id has no tag yet (D-0369). *)
let fresh_check =
  match Sys.getenv_opt "BAGUETTE_DEBUG" with
  | Some ("1" | "true" | "yes" | "on") -> true
  | _ -> false

(* BAGUETTE_PROOF_ORIGINS=<file> (D-0386, a measurement aid, unset by default): every id
   [fresh_lazy] hands out on a proved run is written to <file> as "<id>\t<origin>", the
   origin cut at 96 bytes, so that a checker's time per proof line can be tied back to the
   code that wrote the line (the line's [@c<id>] label names the id). It renders every
   origin, which the writer otherwise leaves unrendered (D-0145), so it slows the solver;
   it changes no byte of the proof and no search decision. *)
let origins_oc =
  match Sys.getenv_opt "BAGUETTE_PROOF_ORIGINS" with
  | Some p when p <> "" ->
      let oc = open_out p in
      at_exit (fun () -> close_out_noerr oc);
      Some oc
  | _ -> None

let origins_on = Option.is_some origins_oc

let write_origin oc id o =
  let o = if String.length o > 96 then String.sub o 0 96 else o in
  let o = String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c) o in
  output_string oc (string_of_int id);
  output_char oc '\t';
  output_string oc o;
  output_char oc '\n'

let fresh_lazy t ~origin =
  t.next_id <- t.next_id + 1;
  (* M9-no-proof-T2: the null writer counts and nothing else. No tag and no bucket, so
     [wipe_level] has nothing to walk; no audit entry, so [live_ids] stays empty. *)
  if not t.null then (
    (match origins_oc with
    | None -> ()
    | Some oc -> write_origin oc t.next_id (origin ()));
    (* [add], not [replace] (D-0369): the id is new ([next_id] only grows), so it is in
       neither table, and [add] puts it where [replace] would (at the head of its bucket)
       without first walking the bucket for it: 1.9 % of the cycles with the proof on qr72
       def went to that walk. Under BAGUETTE_DEBUG the absence is checked. *)
    if fresh_check then
      if Itbl.mem t.tags t.next_id || (t.keep_live && Itbl.mem t.live t.next_id) then
        failwith "invariant violated: D-0369: a fresh id already has a tag";
    if t.keep_live then
      Itbl.add t.live t.next_id (if t.origins then origin else origin_not_kept);
    Itbl.add t.tags t.next_id t.level;
    let lv = t.level in
    (* Not level 0: see [by_lvl]. *)
    if lv > 0 then (
      if lv >= Array.length t.by_lvl then (
        let a = Array.make (max (lv + 1) (2 * Array.length t.by_lvl)) [] in
        Array.blit t.by_lvl 0 a 0 (Array.length t.by_lvl);
        t.by_lvl <- a);
      (match t.by_lvl.(lv) with
      | r :: _ when r.hi = t.next_id - 1 -> r.hi <- t.next_id
      | runs -> t.by_lvl.(lv) <- { lo = t.next_id; hi = t.next_id } :: runs);
      if lv > t.by_hi then t.by_hi <- lv));
  t.next_id

(* Every rule that yields an id comes in two forms: the one taking [~origin] as a
   string, which every caller had, and a [_lazy] one taking a thunk that renders it,
   for the callers on the per-line path ([Justify], [Trace]), which build their origin
   from the line's literals (D-0145; item J6 of D-0140's inventory of costs that grow
   with the run). The string form is the lazy one over a constant. *)
let fresh t ~origin = fresh_lazy t ~origin:(fun () -> origin)

(* Preamble: version line, then the count of model constraints loaded from the .opb.

   A wrong count is not a silent trap: the checker rejects it outright and names the
   right number ("The formula contains 3 constraints, but the rule expected that there
   are 2"), measured. (The historical section 2 of docs/PROOF-FORMAT.md described it as
   one.) What used to be silent was the *consequence* of miscounting inside [Encoding]
   -- a `pol` citing a shifted id. That is gone too: citations are labels. *)
(* End-to-end mode (M14-e2e-verification-T3, D-0187: baguette writes the prefix that
   derives its own rows from cake_pb_cp's verified .opb, off by default). Under `--e2e`
   the proof is checked against the .opb cake_pb_cp wrote, whose row count baguette
   does not know: the `f` line is left out (veripb 3.0.2 accepts that and elaborates the
   right count), and the prefix [Encoding] wrote while the .opb was built ([e2e_prefix],
   a file) is copied in its place. Every `soli` is then relabelled @O[c<id>] and @c<id>
   derived from it by the line [e2e_soli] returns. [None] for both is every byte as
   before. *)
let e2e_soli : (int -> string) option ref = ref None

let copy_file t path =
  let ic = open_in_bin path in
  let buf = Bytes.create 65536 in
  let rec go () =
    let n = input ic buf 0 65536 in
    if n > 0 then (
      output t.oc buf 0 n;
      go ())
  in
  Fun.protect ~finally:(fun () -> close_in ic) go

let header ?e2e_prefix t ~n_model_constraints =
  (* The null writer writes no preamble, but the counter still starts
     where the `f` rule would have put it, so the direct-encoding ids
     [Encoding.start_proof] mints next are the proved run's (D-0126's id rule). *)
  if not t.null then (
    line t "pseudo-Boolean proof version %s" proof_version;
    (* A corrupted proof says so in its own first comment, unconditionally -- not under
       --proof-comments, because the point is that this line cannot be switched off.
       Nothing but [create_hooked] can produce it, so its presence in a file is proof
       that the file came from the mutation gate and its absence is proof that it did
       not. *)
    (match t.hook with
    | Some h ->
        always_comment t
          "DELIBERATELY CORRUPTED PROOF (Writer.For_tests.create_hooked): %s. Emitted by \
           the M1-T26 mutation gate; a normal run cannot produce this line."
          h.banner
    | None -> ());
    match e2e_prefix with
    | None ->
        rule t (Printf.sprintf "f %d" n_model_constraints);
        (* D-0313: where a solution-only proof resumes. [pos_out] counts the bytes still
           in the channel's buffer, so this is the file offset once they are flushed. *)
        t.header_end <- pos_out t.oc
    | Some path -> copy_file t path);
  (* The f rule makes the model constraints ids 1..n. *)
  t.next_id <- n_model_constraints;
  t.n_model <- n_model_constraints;
  (match reuse_rel with
  | Some r when t.pool.on ->
      t.pool.cap <-
        Stdlib.min reuse_cap (Stdlib.max reuse_min (r * n_model_constraints / 1000))
  | _ -> ());
  if t.audit then t.model <- Bytes.make (n_model_constraints + 1) '\001'

let model_ids t =
  let acc = ref [] in
  for i = Bytes.length t.model - 1 downto 1 do
    if Bytes.get t.model i <> '\000' then acc := i :: !acc
  done;
  !acc

(* ------------------------- deletion levels ------------------------------- *)

(* Reasons logged during search are retired on backtrack (docs/PROOF-FORMAT.md section
   5). The writer keeps a current level, and [fresh] tags every id with it; [wipe_level
   l] deletes every id tagged at level l or above. This imitates the level stack VeriPB
   2.0 had, where `# l` put subsequently derived constraints on level l and `w l` wiped
   every constraint on level l and above in one line; VeriPB 3.0 has neither command
   (D-0024), so the tags are ours and the deletions explicit. *)
let set_level t l =
  if l < 0 then invalid_arg "Writer.set_level: negative level";
  (* VeriPB 3.0 has no SetLevel rule -- `#` there introduces a proofgoal id and `# 1`
     is a parse error. The level is still real; it is just ours to carry now, so record
     it and leave a comment where the marker used to be. That comment is emitted
     unconditionally: without it a proof has nothing in it that says where a decision
     began, and the proofs in this project are read by hand. *)
  (* "% level <l>", as [always_comment t "level %d" l] wrote it, through [t.buf]
     rather than a format because there is one per decision (D-0145). *)
  let b = line_buf t in
  Text.string b "% level ";
  Text.int b l;
  put_comment t;
  t.level <- l

let current_level t = t.level

(* Allocate ids at a CHOSEN level for the duration of [f]. D-0045's addendum found that
   nothing could tag a learned constraint below the conflict level, and M2-L1 (the
   learned-constraint type) built this entry point.

   The problem it exists for, measured before it was written (M2-L1, 2026-09-18, by
   hand): [fresh] tags every id with [t.level], unconditionally and with no override,
   and [wipe_level l] deletes every id tagged at level >= l. So a constraint derived at
   the conflict level is deleted by the backjump that retires that level, and a later
   `pol` citing it is rejected -- "Trying to access constraint with ID 3 that has
   already been deleted" (veripb 3.0.2).

   A learned constraint exists precisely to outlive the conflict that produced it, so it
   must be introduced at level 0. Note what this is NOT: it is not a [fresh ~level]
   argument that writes [t.tags] directly. The level is moved for real, by [set_level],
   so that [t.tags] and the emitted proof keep saying the same thing about where an id
   landed (invariant I-X3) instead of only our own table knowing; this is a bracket
   around [set_level] rather than a new allocation path.

   The cost is honest and is two marker lines per bracketed derivation: the `% level l`
   comment on the way in and another on the way out. D-0045's objection to reaching for
   [set_level] was that it puts a marker "in the middle of a derivation" -- true, and the
   answer is that this brackets a WHOLE derivation rather than sitting inside one.

   [f] is run at [l] and the level is restored even if it raises, because a writer left
   at the wrong level would mis-tag every id minted after it and the failure would
   surface as a deletion somewhere else entirely. *)
let with_level t l f =
  let saved = t.level in
  if saved = l then f ()
  else (
    set_level t l;
    let r =
      try f ()
      with e ->
        set_level t saved;
        raise e
    in
    set_level t saved;
    r)

(* The level an id is tagged with, or [None] if the id is not tagged -- it was retired,
   or it is a model row, which nothing tags. A test that wants to see WHERE an id landed
   asks here rather than grepping the proof. *)
let tag_of t id = Itbl.find_opt t.tags id

(* ------------------------------------------------------------------ reading it back

   [set_level] is the only thing that writes a level marker, so the spelling belongs
   here rather than in each test that greps a proof for it. The reason this is a
   function and not a convention: a test that hard-codes a spelling does not FAIL when
   that spelling moves -- it finds nothing, and an assertion of the form
   `not (contains "# 1" proof)` passes vacuously. A test that has silently stopped
   testing is worse than a red one, and the 2.0-to-3.0 flip turned up five of them. *)

(* A proof line with its label removed: `@c17 rup ... ;` becomes `rup ... ;`.

   Tests that pin what a rule SAYS want the body; the label is the constraint's name,
   and the checker verifies it for them (a citation of a name that was never bound is a
   parse error, which is the whole point of D-0023's labels). Stripping it here keeps
   such an assertion about the rule rather than about its name. *)
let strip_label line =
  if String.length line > 0 && line.[0] = '@' then
    match String.index_opt line ' ' with
    | Some i -> String.sub line (i + 1) (String.length line - i - 1)
    | None -> line
  else line

(* The rule's text with its decoration removed: label off the front, terminator off the
   back. This is the projection a pin on "what this step says" wants -- every rule is
   labelled and terminated, so a step that derives `@c3 @c4 + 2 d` is emitted as
   `@c17 pol @c3 @c4 + 2 d ;`. (A `rup` carries its own `;` as part of the constraint
   syntax rather than as the rule terminator, so it is unaffected either way.) *)
let rule_body line =
  let l = String.trim (strip_label line) in
  let n = String.length l in
  if n >= 1 && l.[n - 1] = ';' then String.trim (String.sub l 0 (n - 1)) else l

let level_marker l = Printf.sprintf "%% level %d" l

(* [Some l] when [line] is a level marker. VeriPB 3.0 has no SetLevel rule (D-0024), so
   [set_level] leaves the comment `% level l` and that is the only spelling there is. *)
let level_of_line line =
  let line = String.trim line in
  let p = "% level " in
  let k = String.length p in
  if String.length line >= k && String.sub line 0 k = p then
    int_of_string_opt (String.trim (String.sub line k (String.length line - k)))
  else None

(* Does [proof] open decision level [l]? *)
let opens_level l proof =
  List.exists (fun line -> level_of_line line = Some l) (String.split_on_char '\n' proof)

(* Compress a sorted id list into maximal runs, so a backtrack is one `del range`
   line in the common case instead of one id per retired reason. Contiguity is the
   common case exactly because ids are handed out in order and a level's constraints
   are derived consecutively.

   A run is INCLUSIVE of both ends: [(3, 5)] means the ids 3, 4 and 5. `del range`
   is not -- see [del_run] below, which is where the two conventions meet. *)
let runs ids =
  let rec go acc lo hi = function
    | [] -> List.rev ((lo, hi) :: acc)
    | x :: rest when x = hi + 1 -> go acc lo x rest
    | x :: rest -> go ((lo, hi) :: acc) x x rest
  in
  match ids with [] -> [] | x :: rest -> go [] x x rest

(* The deletion rule that retires exactly the inclusive run [lo, hi] and nothing else.

   **`del range LO HI` deletes the HALF-OPEN span [LO, HI)**: the constraint named by
   HI survives. That is not a reading of a grammar, it is measured against VeriPB
   3.0.2 -- the checker of record -- and it is pinned by [test_v3_del_range_semantics]
   in test/unit/test_proof.ml, which runs the checker rather than asserting our own
   text. Until M1-T22 we emitted `del range lo hi` for an inclusive run, so every run of
   two or more ids left its last id live in the checker while [t.tags] and (under
   audit) [t.live] had already dropped it -- the I-X3 mirror disagreeing with the
   thing it mirrors. Not unsound; the proof simply kept a constraint it believed gone.

   So the run [lo, hi] is written `del range <lo> <hi+1>`, and there is a catch: in
   3.0 every reference is a LABEL, and an unbound label is a hard parse error --
   "The label `@c9` is not assigned to a constraint ID". When [hi] is the newest id
   the writer has handed out there is no `@c(hi+1)` yet, so the range cannot name its
   own upper bound and the run goes out as an explicit `del id` list instead. That is
   still ONE line -- `del id` takes a list -- it is only longer. Both shapes delete
   the same set; the fallback is about what can be spelled, not about semantics.

   The hi+1 label may itself already be deleted (a lower-level run retired it
   earlier). That is fine and is measured too: a deleted label still resolves, and
   `del range` tolerates already-deleted ids inside the span.

   ---- the newest-id run costs two short lines, not one citation per id (M1-T29) ----

   The paragraph above is why that fallback existed; what follows is why it is gone.
   The run [lo, hi] with [hi] the newest id is now written as a PAIR of rules --

     del range @c<lo> @c<hi> ;      the half-open span [lo, hi): everything but [hi]
     del id    @c<hi> ;             and then [hi] itself

   -- which is two lines of bounded length instead of one line carrying [hi - lo + 1]
   citations. The run's own last id is a label that certainly exists (we just handed
   it out), so nothing here needs a bound that has not been assigned yet.

   The two routes this replaces, and why neither was taken:

   * A NUMERIC exclusive bound, `del range @c<lo> <hi+1>`. It is one line and 3.0.2
     does tolerate an integer one past the last id -- measured -- but it reintroduces
     the bare-integer citation D-0023's labels removed, at the one site where the
     bound is the thing most likely to drift. It is also brittle in a way worth
     recording: measured against 3.0.2, `<hi+1>` is accepted and `<hi+2>` is a hard
     error ("Accessing the database out of bound with index 6. The index should be
     between -6 and 5"), while `<hi>` silently under-deletes. A spelling whose only
     legal value is the one we compute is a spelling with no margin.
   * Minting one extra always-live constraint past the newest id, purely to give the
     range an upper bound to name. That is O(1) proof text per backtrack but leaves a
     constraint in the checker's database per backtrack, which trades a term that
     grows with the reasons at ONE level for one that grows with the whole search, and
     adds a rule that means nothing.

   The pair also makes the dangerous direction LOUD, which is the reason to prefer it
   over the numeric bound even setting D-0023 aside. Over-deletion is the silent
   failure -- a range whose upper bound is one too high retires a constraint a later
   line may cite (since D-0039 a trace line is RUP in sequence and may cite a hole's
   line, which I-S4 requires to outlive it), and nothing in our own bookkeeping notices,
   because an over-deleted id is not an un-retired id and the I-X2 audit is checking us
   against ourselves. Here an upper bound one too high is caught by the very next rule,
   measured against 3.0.2 in [test_v3_del_pair_spelling]:

     - `@c<hi+1>` not yet assigned -> "The label `@c6` is not assigned to a
       constraint ID at line 6 col 15" (a parse error naming the label -- D-0023's
       trap staying closed);
     - `@c<hi+1>` assigned -> "Trying to access constraint with ID 5 that has already
       been deleted", raised by the trailing `del id`.

   Deletion ORDER is unchanged in the sense I-S4 needs: both rules of the pair retire
   ids from the same doomed set of the same [wipe_level] call, so no line survives its
   own citee any longer or shorter than it did before. What changed is only how many
   tokens the retirement is spelled with.

   The cost, stated rather than left to be found: for a run of 2, 3 or 4 ids the pair
   is a few bytes LONGER than the list it replaces (about 39 bytes against 8 + 6n).
   It is used unconditionally anyway -- a threshold would buy back ~0.5% of today's
   proof bytes at the price of a second shape that fires on no shipped model and is
   therefore exercised by nothing but a unit test, and this project's signature defect
   is a check that cannot see its own subject fail. One shape, exercised 14 times by
   the model suite, is worth more than the bytes. *)
let del_id t id =
  let b = line_buf t in
  Text.string b "del id ";
  add_cite b id;
  Text.string b " ;";
  put_line t

let del_range t lo hi =
  let b = line_buf t in
  Text.string b "del range ";
  add_cite b lo;
  Text.char b ' ';
  add_cite b hi;
  Text.string b " ;";
  put_line t

let del_run t (lo, hi) =
  if lo = hi then del_id t lo
  else if hi < t.next_id then del_range t lo (hi + 1)
  else (
    del_range t lo hi;
    del_id t hi)

let pooled p id =
  let i = id lsr 3 in
  i < Bytes.length p.bits
  && Char.code (Bytes.unsafe_get p.bits i) land (1 lsl (id land 7)) <> 0

let set_pooled p id on =
  let i = id lsr 3 in
  if i >= Bytes.length p.bits then (
    let b = Bytes.make (Stdlib.max (i + 1) (2 * Bytes.length p.bits)) '\000' in
    Bytes.blit p.bits 0 b 0 (Bytes.length p.bits);
    p.bits <- b);
  let c = Char.code (Bytes.unsafe_get p.bits i) and m = 1 lsl (id land 7) in
  let was = c land m <> 0 in
  if on && not was then (
    Bytes.unsafe_set p.bits i (Char.unsafe_chr (c lor m));
    p.n_alive <- p.n_alive + 1)
  else if (not on) && was then (
    Bytes.unsafe_set p.bits i (Char.unsafe_chr (c land lnot m));
    p.n_alive <- p.n_alive - 1)

(* A match, not [= Some dormant_tag]: the polymorphic equality on an option was a C call
   ([caml_equal]) per lookup, on every revival, deletion and eviction (D-0391). *)
let is_dormant t id =
  match Itbl.find_opt t.tags id with Some l -> l = dormant_tag | None -> false

(* The pool's side of a deletion (called before the tag goes): the id is no longer pooled,
   nor dormant. Its [rkey] entry goes stale. *)
let pool_forget t id =
  let p = t.pool in
  if pooled p id then (
    if is_dormant t id then p.n_dormant <- p.n_dormant - 1;
    set_pooled p id false)

(* A pooled id at its wipe: tagged dormant (no wipe reaches it), in the checker's database
   still. *)
let dormant_origin () = "a dormant trace line (D-0386)"

let fall_asleep t id =
  let p = t.pool in
  Itbl.replace t.tags id dormant_tag;
  (* The audit (on by default in bin/main.ml) keeps each live id's origin thunk, which
     closes over the line's literals; a dormant line keeps a constant one. Without this the
     pool's dormant lines held their literal lists: the solver's peak RSS on
     2015_is_A3PZaPjnUz went from 0.90 GB to 2.14 GB with 220 000 dormant lines. *)
  if t.keep_live then Itbl.replace t.live id dormant_origin;
  Queue.push id p.dormant;
  p.n_dormant <- p.n_dormant + 1;
  if p.n_dormant > p.mx_dormant then p.mx_dormant <- p.n_dormant;
  (* the queue keeps stale entries (revived or deleted ids); rebuilt when they dominate *)
  if Queue.length p.dormant > (2 * p.n_dormant) + 65536 then (
    let q = Queue.create () in
    let seen = Itbl.create p.n_dormant in
    Queue.iter
      (fun i ->
        if is_dormant t i && not (Itbl.mem seen i) then (
          Itbl.add seen i ();
          Queue.push i q))
      p.dormant;
    Queue.clear p.dormant;
    Queue.transfer q p.dormant)

(* [evict], defined with [delete_many] below. *)
let evict_ref : (t -> unit) ref = ref (fun _ -> ())
let evict t = !evict_ref t

let debug_xcheck =
  match Sys.getenv_opt "BAGUETTE_DEBUG" with
  | Some ("1" | "true" | "yes" | "on") -> true
  | _ -> false

(* [wipe_level t l] retires every id tagged at level [l] or above: the set VeriPB 2.0's
   `w l` retired. VeriPB 3.0 has no `w` (it dropped the level stack that D-0008 built
   backtracking on), so the set is computed here from [t.tags] and deleted explicitly
   with [del_run] (D-0024 is the record of what `w` did and why this imitates it).

   The set is "tagged at level >= l", not "derived since the level was set". The two
   differ as soon as a level is re-entered after an interlude at a lower one, which is
   what search does on every branch: level 1, level 0, two root prunings, level 1 again.
   The root prunings must survive.

   The cost is honest and belongs in the record: PROOF-FORMAT section 5's whole argument
   for levels was one proof line per backtrack rather than one deletion per reason, and
   that argument is gone. Runs recover most of it -- a level's ids are usually
   consecutive, so it is usually still one or two lines -- but "usually" is not
   "always", and a level whose ids interleave with deletions costs a pair of lines per
   run. What the proof no longer grows with, since M1-T29, is the number of reasons
   retired at one level: every shape [del_run] can emit is of bounded length.
   [del_run] is what turns an inclusive run into a rule; `del range` is half-open and
   that difference is the whole of M1-T22.

   The current level does not move on a wipe, as VeriPB 2.0's level stack did not, so
   that the mirror stays exact (invariant I-X3). *)
let wipe_level t l =
  (* No backjump may retire a learned constraint (M2-L4: learned constraints are owned by
     the retention database, which alone deletes them). This check makes that structural
     instead of a fact about [Search]'s call sites.

     A learned constraint is introduced at level 0 ([Justify.with_level ctx 0], the
     bracket M2-L1 built for D-0045's addendum) precisely so that no backjump retires
     it. Levels are
     non-negative, so the ONLY wipe that could reach a level-0 tag is [wipe_level 0] --
     and every caller in lib/ passes a decision level, which is >= 1. That was true by
     inspection and would have stayed true only by inspection: a fifth call site passing
     0 would have deleted every learned constraint on the page, silently from our side
     (a second [forget] is a no-op, so the I-X2 audit cannot see the resulting double
     delete -- D-0045) and loudly from the checker's, a long way from the mistake.

     There is no legitimate [wipe_level 0]. Retiring the level-0 lines is [Trace]'s
     [permanent_ids] and [Retention.retire_all], each of which deletes what it owns and
     nothing else. So this refuses rather than documents. *)
  if l <= 0 then
    invalid_arg
      "Writer.wipe_level: level must be >= 1. Level 0 holds the learned constraints and \
       the permanent trace lines, whose lifetimes are owned by Retention and Trace \
       respectively (M2-L4); no backjump may retire them.";
  (* The doomed ids in ascending order without a sort in the usual case
     (M11-complexity-T5, D-0145). A bucket is newest first, so the fold below lists the
     ids it keeps oldest first, in front of the higher levels' ids already collected. Ids
     are handed out in order, so a higher level's ids are usually all newer and the whole
     list is ascending as built; a level re-entered after an interlude at a lower one can
     break that, and then the list is sorted, which is what it always was. Ids are
     distinct, so either way it is the sorted set the old [List.sort compare] gave. *)
  let doomed_ids = ref [] in
  for lv = t.by_hi downto l do
    doomed_ids :=
      List.fold_left
        (fun acc r ->
          let acc = ref acc in
          for id = r.hi downto r.lo do
            match Itbl.find_opt t.tags id with
            | Some lv' when lv' = lv -> acc := id :: !acc
            | _ -> ()
          done;
          !acc)
        !doomed_ids t.by_lvl.(lv);
    t.by_lvl.(lv) <- []
  done;
  if t.by_hi >= l then t.by_hi <- l - 1;
  let rec ascending = function
    | (a : int) :: (b :: _ as rest) -> a < b && ascending rest
    | _ -> true
  in
  (* [sort_uniq]: since D-0336 an id [retag] moved away from a level and back to it can
     sit in that level's bucket twice (the old run and the new one); it is deleted once. *)
  let doomed =
    if ascending !doomed_ids then !doomed_ids else List.sort_uniq Int.compare !doomed_ids
  in
  (* The old whole-table computation, kept one wave as a BAGUETTE_DEBUG cross-check.
     [proof] cannot see [Baguette_core.Debug], hence its own read of the flag. *)
  if debug_xcheck then
    if
      not
        (List.equal Int.equal doomed
           (Itbl.fold (fun id lv acc -> if lv >= l then id :: acc else acc) t.tags []
           |> List.sort Int.compare))
    then
      failwith
        "invariant violated: Writer.wipe_level per-level doomed set = whole-table fold";
  (* THE TRACE-LINE POOL (D-0386): a pooled id is not deleted but made dormant. *)
  let doomed =
    if not t.pool.on then doomed
    else
      let doomed, sleepers = List.partition (fun id -> not (pooled t.pool id)) doomed in
      List.iter (fall_asleep t) sleepers;
      doomed
  in
  List.iter (Itbl.remove t.tags) doomed;
  List.iter (del_run t) (runs doomed);
  if t.keep_live then List.iter (Itbl.remove t.live) doomed;
  if t.pool.on && t.pool.n_dormant > t.pool.cap then evict t

(* Move a live derived id to level [l] (D-0336, M19-config-T25: trail saving). The id's
   tag becomes [l], and for [l > 0] a run of that one id goes in front of level [l]'s
   bucket; the run it sat in at its old level stays where it is and is skipped there by
   [wipe_level], which keeps an id only when its tag names the bucket's level (the tag is
   the authority, see [by_lvl]). So from now on the id is deleted by [wipe_level l'] for
   [l' <= l] and by nothing at the old level; at level 0 only an explicit [delete] retires
   it. The one caller is the CDCL loop's saved trail: a backjump keeps the trace lines of
   the entries it saves by moving them to level 0 before the wipe, and a replayed entry
   takes its line back to the level it is pushed at. The null writer keeps no tag, so
   there it does nothing. Refused for an id with no tag (a model row, an objective
   constraint, a deleted id): moving what this writer does not track as a live derived id
   would hand its deletion to a level that was never its owner. *)
let retag t id l =
  if l < 0 then invalid_arg "Writer.retag: negative level";
  if not t.null then
    match Itbl.find_opt t.tags id with
    | None ->
        invalid_arg
          (Printf.sprintf "Writer.retag: @c%d is not a live derived id of this writer" id)
    | Some lv when lv = l -> ()
    | Some _ ->
        Itbl.replace t.tags id l;
        if l > 0 then (
          if l >= Array.length t.by_lvl then (
            let a = Array.make (max (l + 1) (2 * Array.length t.by_lvl)) [] in
            Array.blit t.by_lvl 0 a 0 (Array.length t.by_lvl);
            t.by_lvl <- a);
          t.by_lvl.(l) <- { lo = id; hi = id } :: t.by_lvl.(l);
          if l > t.by_hi then t.by_hi <- l)

(* The level a live derived id is tagged at, [None] for an id with no tag ([tag_of],
   which the tests reach, read by the saved trail's debug checks). *)
let tag_level = tag_of

(* ------------------------- the test hook, applied -----------------------
   Both are the identity for every writer [create] built: [t.hook] is [None] there and
   cannot become anything else. The corruptions themselves are test/unit/mutation.ml's
   (M22-review-T9, D-0296). *)

(* Ids a corrupted citation may name: the model rows, which nothing retires, plus the
   derived ids still tagged live. Citing a retired id is a rejection about the
   DATABASE ("Trying to access constraint with ID N that has already been deleted"),
   not about the derivation -- the text harness had to reconstruct this set by
   replaying every `del` in the proof, which is where M1-T22's half-open off-by-one
   lived. A wrong answer here can only make the knob decline to fire, never manufacture
   a pass. *)
let citable_ids t =
  let live = ref [] in
  Itbl.iter (fun id _ -> live := id :: !live) t.tags;
  for i = t.n_model downto 1 do
    live := i :: !live
  done;
  List.sort_uniq Int.compare !live

(* What [pol] emits: the hook's rewrite of the step, or the step. *)
let corrupt_pol t ~origin (p : Pol.t) =
  match t.hook with
  | None -> p
  | Some h -> h.on_pol ~citable:(fun () -> citable_ids t) ~origin p

(* The same for the claim rules, [rup] and [red]. *)
let corrupt_claim t ~origin (c : Opb.constr) =
  match t.hook with None -> c | Some h -> h.on_claim ~origin c

(* ------------------------------ rules ------------------------------------ *)

(* Every rule below that yields an id takes its label from the id it is ABOUT to be
   given: the body is written first, labelled [t.next_id + 1], and [fresh] then hands
   out exactly that id. *)

(* A cutting-planes derivation, and the ONLY way this module writes a `pol` line.

   Every `pol` goes through [corrupt_pol] and [Pol.write_labelled], so there is no
   emission path the mutation knobs cannot reach and none that writes unlabelled text.
   A [pol_raw] taking reverse-Polish text built elsewhere used to sit beside it; it had
   no caller anywhere in the tree and was deleted (M1-T39). Three reasons, and the first
   is the one that makes this a decision rather than tidying:

   1. It bypassed [corrupt_pol], so it was the one emission path the mutation harness
      could not reach. D-0030 (a mutation lane must judge a derivation, not a grammar)
      makes it structurally impossible for a knob to fire in a normal run; the dual
      obligation is that no emission path is structurally
      incapable of being corrupted, or a future caller gets a derivation no lane can
      ever gate. A proof step this file writes must be a proof step this file can
      knowingly break.
   2. It bypassed [Pol.to_string_cited], so it emitted positional text where everything
      else emits labels. A caller would have had to re-derive the labelling
      rule this module already knows -- the "a project-wide fact copied into several
      files" failure this tree has recorded twice already (Checker.find, and the
      level-marker spellings that D-0023's round collapsed into this module).
   3. Nothing is lost. [Pol.t] spans the whole cutting-planes vocabulary
      docs/PROOF-FORMAT.md section 2a lists -- ids, literal axioms, `+`, `* k`, `d k`,
      `s`, `w v` -- so there is no derivation the raw form could state that [pol]
      cannot. It bought no expressiveness, only an unchecked path. *)
let pol_lazy t ~origin p =
  (* Every rule that yields an id yields one from the null writer and
     renders nothing; the guard sits before the shape counters so `--stats` cannot
     report a `pol` that was never written. *)
  if t.null then fresh_lazy t ~origin
  else
    (* [corrupt_pol] is the identity for every writer [create] built. *)
    let p = corrupt_pol t ~origin p in
    (* "@c<id> pol <expression> ;", in [t.buf] (D-0145: it was the label, then "pol "
       and the expression concatenated, then [rule]'s format, four copies). The token
       count is the walk's own (D-0209), [Pol.tokens p]. *)
    let id = t.next_id + 1 in
    let b = line_buf t in
    add_label b id;
    Text.string b "pol ";
    let n = Pol.write_labelled b p in
    Text.string b " ;";
    put_line t;
    t.n_pol <- t.n_pol + 1;
    t.pol_tokens <- t.pol_tokens + n;
    if n > t.pol_tokens_max then (
      t.pol_tokens_max <- n;
      t.pol_widest <- origin);
    let id' = fresh_lazy t ~origin in
    assert (id = id');
    id

let pol t ~origin p = pol_lazy t ~origin:(fun () -> origin) p

(* Reverse unit propagation of a PB constraint: the checker finds the derivation by
   unit propagation. A justification is written as `rup` wherever unit propagation
   closes it and as `pol` only where it cannot (docs/PROOF-FORMAT.md section 2a;
   lib/core/justify.ml's header says why).

   The body already ends in " ;" (Opb.constr_to_string), which is the rule terminator,
   so this goes through [line] rather than [rule]: `rup ... ; ;` is a syntax error. *)
let rup_lazy t ~origin c =
  if t.null then fresh_lazy t ~origin
  else
    let c = corrupt_claim t ~origin c in
    let id = t.next_id + 1 in
    t.n_rup <- t.n_rup + 1;
    (* "@c<id> rup <body> ;" in [t.buf], one call to the channel (D-0145). *)
    let b = line_buf t in
    add_label b id;
    Text.string b "rup ";
    add_constr_body b c;
    Text.string b " ;";
    put_line t;
    fresh_lazy t ~origin

let rup t ~origin c = rup_lazy t ~origin:(fun () -> origin) c

(* D-0270: an order variable's bridge HALF (Encoding.order_bridge), written straight into
   the line buffer from its bounds, with no list of terms. The bytes are [rup]'s for

     B1'  Σ_{w=lo+1..hi} +1 x_ge_w  +k ~x_ge_v >= k        ([b1], k = v - lo)
     B2'  Σ_{w=lo+1..hi} +1 ~x_ge_w +K x_ge_v  >= K        (K = hi - lo - k + 1)

   The term lists [rup] needs cost about 2 GB of transient heap for a variable of 22.5 M
   rungs (a liner-sf objective), allocated at a citation late in the search, when the
   live heap is largest; this writes the same line with the buffer alone. Not a mutation
   knob's site: the lanes corrupt a half by its text (scripts/mutate_proof.sh). *)
let rup_ladder_half t ~origin ~name ~bounds:(lo, hi) ~v ~b1 =
  if t.null then fresh_lazy t ~origin:(fun () -> origin)
  else (
    t.n_rup <- t.n_rup + 1;
    let b = line_buf t in
    add_label b (t.next_id + 1);
    Text.string b "rup ";
    for w = lo + 1 to hi do
      Text.string b "+1 ";
      Text.lit b (if b1 then Lit.ge name w else Lit.negate (Lit.ge name w));
      Text.char b ' '
    done;
    let k = v - lo in
    let d = if b1 then k else hi - lo - k + 1 in
    Text.char b '+';
    Text.int b d;
    Text.char b ' ';
    Text.lit b (if b1 then Lit.negate (Lit.ge name v) else Lit.ge name v);
    Text.string b " >= ";
    Text.int b d;
    Text.string b " ;";
    put_line t;
    fresh_lazy t ~origin:(fun () -> origin))

(* Reverse unit propagation of a clause -- the common case. *)
(* Without a hook the clause is written from its literals (D-0384): "+1 <lit> " per
   literal and ">= 1", the bytes [add_constr_body] writes for [Opb.clause lits], without
   building the clause's list of (1, l) terms that only the mutation hook reads. Nearly
   every line the search writes is one ([Trace]'s lines go through
   [Justify.emit_rup_clause_lazy]). A writer with a hook, or the null writer, takes
   [rup_lazy]'s path as before. *)
let rup_clause_lazy t ~origin lits =
  match t.hook with
  | None when not t.null ->
      let id = t.next_id + 1 in
      t.n_rup <- t.n_rup + 1;
      let b = line_buf t in
      add_label b id;
      Text.string b "rup ";
      List.iter
        (fun l ->
          Text.string b "+1 ";
          Text.lit b l;
          Text.char b ' ')
        lits;
      Text.string b ">= 1 ;";
      put_line t;
      fresh_lazy t ~origin
  | _ -> rup_lazy t ~origin (Opb.clause lits)

let rup_clause t ~origin lits = rup t ~origin (Opb.clause lits)

(* A clause's `rup` with its HINT LIST (D-0393): "@c<id> rup <clause> : ~ @c<h1> .. @c<hk> ;".
   Hinted, veripb 3.0.2 propagates the negated clause ([~]) and then the listed lines, in
   order, and nothing else of the database; unhinted it propagates the whole database, which
   on the `is` family's proofs means the objective's rows (D-0390 sections 2 and 4). The hint
   follows a `:` before the terminator, as [implied]'s does. The caller owns the claim that the
   listed lines suffice: a hint too short is a REJECTED line, never a weaker one, so a caller
   that cannot show it writes [rup_clause_lazy] instead. A writer with a hook writes the claim
   the hook returns, with the same hints. *)
let rup_clause_hinted_lazy t ~origin ~hints lits =
  if t.null then fresh_lazy t ~origin
  else
    let id = t.next_id + 1 in
    t.n_rup <- t.n_rup + 1;
    let b = line_buf t in
    add_label b id;
    Text.string b "rup ";
    (match t.hook with
    | None ->
        List.iter
          (fun l ->
            Text.string b "+1 ";
            Text.lit b l;
            Text.char b ' ')
          lits;
        Text.string b ">= 1"
    | Some h -> add_constr_body b (h.on_claim ~origin (Opb.clause lits)));
    Text.string b " : ~";
    List.iter
      (fun h ->
        Text.char b ' ';
        add_cite b h)
      hints;
    Text.string b " ;";
    put_line t;
    fresh_lazy t ~origin

let reuse_enabled t = t.pool.on

let without_reuse f =
  reuse_suspended := true;
  Fun.protect ~finally:(fun () -> reuse_suspended := false) f

let reuse_stats_registered = ref false

(* BAGUETTE_TRACE_REUSE_HOT's table: has a clause of this fingerprint been written before?
   It answers true and keeps the slot, or records the clause and answers false. A slot holds
   one fingerprint, so a collision forgets the older clause (it is then written once more
   before it is pooled), never the reverse. *)
let seen_before p (key : int array) =
  if Array.length p.seen = 0 then p.seen <- Array.make (1 lsl seen_bits) 0;
  let slot = key.(1) land ((1 lsl seen_bits) - 1) and v = key.(2) lor 1 in
  if p.seen.(slot) = v then true
  else (
    p.seen.(slot) <- v;
    false)

(* [rup_clause_lazy] through the trace-line pool (D-0386, see [pool]): [key] is the clause
   [lits] as [Justify] packs it, sorted. A dormant line stating it is revived (retagged to
   the current level, nothing written); otherwise the line is written and pooled. A live
   pooled line of the same clause is not shared (its level may be wiped before the
   caller's), the new line takes the key. Off, or for a null or hooked writer, this IS
   [rup_clause_lazy]. *)
let rup_clause_reusable ?hints t ~origin ~key lits =
  let rup_clause_lazy t ~origin lits =
    match hints with
    | None -> rup_clause_lazy t ~origin lits
    | Some hints -> rup_clause_hinted_lazy t ~origin ~hints lits
  in
  if (not t.pool.on) || t.null || Option.is_some t.hook then
    rup_clause_lazy t ~origin lits
  else
    let p = t.pool in
    if not !reuse_stats_registered then (
      reuse_stats_registered := true;
      if Sys.getenv_opt "BAGUETTE_DIAG" = Some "1" then
        at_exit (fun () ->
            Printf.eprintf
              "baguette: trace reuse (D-0386) cap=%d pooled=%d revived=%d dormant=%d \
               evicted=%d first=%d max_dormant=%d model=%d\n"
              p.cap p.n_pooled p.n_revived p.n_dormant p.n_evicted p.n_first p.mx_dormant
              t.n_model));
    match Ktbl.find_opt p.rkey key with
    | Some id when is_dormant t id ->
        p.n_dormant <- p.n_dormant - 1;
        p.n_revived <- p.n_revived + 1;
        (* dormant until now; the current level's from now on, as a fresh line would be *)
        retag t id t.level;
        id
    | None when reuse_hot && not (seen_before p key) ->
        (* its first writing: recorded, not pooled *)
        p.n_first <- p.n_first + 1;
        rup_clause_lazy t ~origin lits
    | prev ->
        let id = rup_clause_lazy t ~origin lits in
        (* a live pooled copy is not shared: it is deleted at its own wipe *)
        (match prev with Some old -> set_pooled p old false | None -> ());
        Ktbl.replace p.rkey key id;
        set_pooled p id true;
        (* the stale entries out, when they are most of the table *)
        if Ktbl.length p.rkey > (2 * p.n_alive) + 65536 then
          Ktbl.filter_map_inplace (fun _ i -> if pooled p i then Some i else None) p.rkey;
        p.n_pooled <- p.n_pooled + 1;
        id

(* ---------------- stating what a step CONCLUDES (M1-T51) ------------------

   [pol] writes a derivation and nothing else. Its conclusion is whatever the reverse-
   Polish expression happens to evaluate to, and until this rule existed the proof
   contained no statement of what the propagator BELIEVED it had derived. A `pol` that
   computes something strictly weaker than the bound the propagator then pruned to is
   a sound proof line under an unsound prune, and the checker has nothing to object
   to. M1-T42 (the integer veripb builders of test_prop.ml) could only reach 8 of its 9
   cells for exactly this reason: every `pol`
   guard in the suite was a regex over emitted text, so it could see the derivation
   change shape but never see the checker judge it.

   [implied] closes that. `ia C : @hint ;` asks the checker whether [C] is
   syntactically implied by the constraint at [hint] -- a one-constraint check, no
   search -- and it is the missing half of a `pol`: the derivation says how, the `ia`
   says what.

   docs/PROOF-FORMAT.md section 2a lists `ia` and the trap below (its table lacked it
   until M1-T51). The measured rejection wording, for a lane that asserts this control
   fires:

     "Expected constraint is not syntactically implied by the constraint at the hint."

   The hint is mandatory here even though the checker accepts the rule without one.
   Unhinted, `ia C ;` searches the WHOLE database and 3.0.2 says so ("Constraint not
   syntactically implied by any constraint in the database"), which makes it a much
   weaker control than it looks: the claim being implied by some ladder clause or some
   older derivation says nothing about the `pol` on the line above. A control that can
   be satisfied by a constraint other than its subject is this project's signature
   failure mode. The hint is what makes the rule name its subject.

   The syntax was not guessed: `ia <body> : @chint ;` -- the hint follows a `:`, before
   the terminator, exactly as [red]'s witness does. After the `;` it is not a hint at
   all: it is parsed as the LABEL OF THE NEXT RULE, so `ia C ; @c1` verifies against the
   whole database and a bogus `ia C ; @NOPE` verifies too. That is the trap this comment
   exists to record.

   It yields an id like any other rule, so I-X2 applies to what it hands back. *)
let implied_lazy t ~origin ~hint c =
  if t.null then fresh_lazy t ~origin
  else
    let c = corrupt_claim t ~origin c in
    let id = t.next_id + 1 in
    (* "@c<id> ia <body> : @c<hint> ;" (D-0145). *)
    let b = line_buf t in
    add_label b id;
    Text.string b "ia ";
    add_constr_body b c;
    Text.string b " : ";
    add_cite b hint;
    Text.string b " ;";
    put_line t;
    fresh_lazy t ~origin

let implied t ~origin ~hint c = implied_lazy t ~origin:(fun () -> origin) ~hint c

(* Redundance-based strengthening: used only to introduce definitions (direct-encoding
   channelling, reified variables). The witness maps variables to 0, 1 or a literal. *)
type witness_value = Zero | One | To of Lit.t

(* "@c<id> red <body> : <witness> ;" in [t.buf] (D-0384), the bytes [line]'s format wrote
   from [label_for], [Opb.constr_body] and the witness's [Printf]: the body is
   [add_constr_body] (pinned to [Opb.constr_body] by test_proof.ml), a witness entry is
   [Lit.var_name] ([Text.var]), " -> " and "0", "1" or [Lit.to_string] ([Text.lit]), the
   entries joined by one space. A bits variable's atom is two `red` lines when first
   named ([Encoding.ensure_atom]), and through the format they were 18 % of a proved
   road-cons node and 10 % of an ATSP one (D-0384 section 1). Written as [line] wrote it:
   refused once the proof has ended, one call to the channel, counted in [emit_lines], and
   not ticking the deadline (which [line] did not), so a stop before the search falls
   where it fell. *)
let red_lazy t ~origin ~witness c =
  (match witness with [] -> invalid_arg "Writer.red: empty witness" | _ -> ());
  if t.null then fresh_lazy t ~origin
  else
    let c = corrupt_claim t ~origin c in
    if t.finished then invalid_arg "Writer: the proof has already ended";
    (* `red <constraint> : <witness> ;` -- the rule ends at the first `;`, so a witness
       written after one is silently not a witness, and the checker says "A witness must
       be specified for the red-rule". Measured. *)
    let id = t.next_id + 1 in
    let b = line_buf t in
    add_label b id;
    Text.string b "red ";
    add_constr_body b c;
    Text.string b " : ";
    List.iteri
      (fun i (v, value) ->
        if i > 0 then Text.char b ' ';
        Text.var b v;
        Text.string b " -> ";
        match value with
        | Zero -> Text.char b '0'
        | One -> Text.char b '1'
        | To l -> Text.lit b l)
      witness;
    Text.string b " ;";
    Text.char b '\n';
    let t0 = if !emit_clock then emit_now () else 0 in
    enter t;
    Text.output t.oc b;
    incr emit_lines;
    if !emit_clock then emit_us := !emit_us + (emit_now () - t0);
    Text.shrink b ~keep:buf_keep;
    leave t;
    fresh_lazy t ~origin

let red t ~origin ~witness c = red_lazy t ~origin:(fun () -> origin) ~witness c

(* ---------------------------- deletion ----------------------------------- *)

let forget t id =
  if t.audit then (
    if t.keep_live then Itbl.remove t.live id;
    if id > 0 && id < Bytes.length t.model then Bytes.set t.model id '\000')

(* The id a conclusion cites, discharged by it (D-0391): out of the audit's set as [forget]
   takes it, and out of [tags] too, since the audit's set is read from [tags] (see
   [keep_live]). Nothing is written after a conclusion, so no wipe or tag read of it can
   follow. *)
let discharge t id =
  Itbl.remove t.tags id;
  forget t id

let delete_many t ids =
  match ids with
  | [] -> ()
  | _ when t.null -> ()
  | _ ->
      let b = line_buf t in
      Text.string b "del id ";
      List.iteri
        (fun i id ->
          if i > 0 then Text.char b ' ';
          add_cite b id)
        ids;
      Text.string b " ;";
      put_line t;
      (* the pool reads the tag (dormant or not) before it goes *)
      if t.pool.on then List.iter (pool_forget t) ids;
      List.iter (Itbl.remove t.tags) ids;
      List.iter (forget t) ids

let delete t id = delete_many t [ id ]

(* The oldest dormant lines deleted, down to seven eighths of the cap, 4 096 ids a line. A
   dormant id can sit in the queue twice (dormant, revived, dormant again); [taken] keeps a
   line from naming it twice, and once deleted it is not dormant any more. *)
let () =
  evict_ref :=
    fun t ->
      let p = t.pool in
      let target = p.cap - (p.cap / 8) in
      let out = ref [] and n = ref 0 and taken = Itbl.create 4096 in
      let flush () =
        if !out <> [] then (
          delete_many t (List.rev !out);
          out := [];
          n := 0;
          Itbl.reset taken)
      in
      while p.n_dormant - !n > target && not (Queue.is_empty p.dormant) do
        let id = Queue.pop p.dormant in
        if is_dormant t id && not (Itbl.mem taken id) then (
          Itbl.add taken id ();
          p.n_evicted <- p.n_evicted + 1;
          out := id :: !out;
          incr n;
          if !n >= 4096 then flush ())
      done;
      flush ()

(* Every dormant line deleted (before the conclusion: I-X2, and the audit's empty live set). *)
let flush_pool t =
  if t.pool.on && t.pool.n_dormant > 0 then (
    let ids =
      Queue.fold
        (fun acc id -> if is_dormant t id then id :: acc else acc)
        [] t.pool.dormant
      |> List.sort_uniq Int.compare
    in
    let rec chunks = function
      | [] -> ()
      | l ->
          let rec take k acc = function
            | x :: r when k > 0 -> take (k - 1) (x :: acc) r
            | r -> (List.rev acc, r)
          in
          let c, r = take 4096 [] l in
          delete_many t c;
          chunks r
    in
    chunks ids;
    Queue.clear t.pool.dormant)

(* A `pol` that states its own conclusion, and the form a propagator should reach for.

   Emits three lines where [pol] emits one:

     @cN   pol <derivation> ;        the reasoning
           ia  <claim> : @cN ;       the claim, checked against that reasoning
           del id @cN ;              the reasoning, retired

   and returns the id of the CLAIM, not of the derivation. Three consequences worth
   stating, because each one was a choice:

   1. The caller receives exactly one id and owes exactly one deletion, so I-X2 reads
      the same as it does for [pol]. The derivation's id never escapes this function.
   2. What escapes is the claim, so a later step that cites this id cites the bound the
      [Explanation] says was derived, not whatever the cutting-planes expression
      happened to evaluate to. Where those differ the difference now surfaces at the
      `ia` instead of propagating silently into the parent derivation.
   3. The derivation is deleted immediately. It has served its purpose the moment the
      `ia` is checked, and leaving it live would make every pruning grow the checker's
      database by two constraints instead of one.

   The internal [pol] goes through [corrupt_pol] exactly as a bare [pol] does, so the
   mutation harness reaches the derivation here through the lanes it already has --
   which is the D-0030 dual obligation in the [pol] comment above, and the reason this
   is a wrapper rather than a second emission path. *)
let pol_concluding_lazy t ~origin ~claim p =
  let derivation = pol_lazy t ~origin p in
  let id = implied_lazy t ~origin ~hint:derivation claim in
  delete t derivation;
  id

let pol_concluding t ~origin ~claim p =
  pol_concluding_lazy t ~origin:(fun () -> origin) ~claim p

(* [delc] takes its constraint reference directly, with no `id` keyword ("Expected a
   constraint ID (label or signed integer) ... but found `id`"). [del] and [core] keep
   theirs. Measured; there is no pattern to infer. *)
let delete_core t id =
  if not t.null then (
    rule t (Printf.sprintf "delc %s" (cite t id));
    Itbl.remove t.tags id;
    forget t id)

(* Move constraints into the core set (after an improving solution, M5). *)
let core t ids =
  match ids with
  | [] -> ()
  | _ when t.null -> ()
  | _ -> rule t (Printf.sprintf "core id %s" (cite_all t ids))

(* ---------------------------- solutions ---------------------------------- *)

let lits_to_string lits = String.concat " " (List.map Lit.to_string lits)

(* [sol] records a solution and derives nothing. The assignment must propagate to a
   total assignment, so hand it every decision variable's literals. *)
let solution t lits =
  if not t.null then (
    (* "sol <lits> ;" in [t.buf] (D-0145: it was the whole assignment as one
       [String.concat], then [Printf], then [rule]'s format). *)
    let b = line_buf t in
    Text.string b "sol ";
    add_lits b lits;
    Text.string b " ;";
    put_line t)

(* [solx] records a solution *and* adds the clause excluding it; that clause is an
   id you own.

   NOT USABLE as it stands: "Logging and excluding a solution with 'solx' is only
   possible if a preserved set is specified". VeriPB 3.0 ties solution exclusion to the
   `preserved` machinery, which this project has no encoding for. Nothing in lib/ or
   bin/ calls it (test_proof.ml does, to pin the refusal); enumeration will have to face
   this. Branch and bound uses `soli` ([improving]) instead. *)
let solution_excluding t ~origin lits =
  if t.null then fresh t ~origin
  else
    let id = t.next_id + 1 in
    rule t (Printf.sprintf "%ssolx %s" (label_for t id) (lits_to_string lits));
    fresh t ~origin

(* Improving solution for optimisation (M5-T1). The checker reads the objective out of
   the .opb, builds the strictly-improving constraint "obj <= <this solution's value> - 1"
   for itself, and hands back its id -- we never write that constraint, so we cannot write
   it wrongly.

   THE ID IT RETURNS IS NOT YOURS TO DELETE, and this is the one place in the writer where
   that is true of an id a rule hands back. Measured on 3.0.2, 2026-09-21: deleting a
   `soli` constraint before the conclusion is an UNCHECKED deletion, and the checker says
   so --

     Warning: Switching from stronger to weaker guarantee using unchecked deletion. This
     means that any solution after this deletion is not necessarily a solution for the
     original problem.

   -- while under --force-checked-deletion the same line is a hard failure ("Checked
   deletion failed ... Proofgoal with ID #1 could not be autoproven"). Since `conclusion
   BOUNDS` is checked AFTER that point, a proof that deletes its own `soli` constraints
   and is then accepted has been accepted under a weakened guarantee: it is the same shape
   as D-0053's `red` over a contradictory database, an acceptance that is not evidence.
   Worse, deleting them silently discards the recorded objective value -- the first
   version of M5-T1 did exactly that and the checker refused the conclusion outright with
   "The claimed upper bound of 2 mismatches the best recorded upper bound of 4".

   So the id is registered in [t.objective] and NOT in [t.live]: it is discharged by the
   conclusion, for precisely the reason docs/PROOF-FORMAT.md section 5 already gives for
   the contradiction `conclusion UNSAT` cites and for `BOUNDS`'s own lower-bound id --
   "they cannot be deleted before being referenced". The audit reports them separately so
   that "nothing was leaked" and "nothing was retired that could not be" stay distinct
   claims rather than one silence. *)
let improving t ~origin lits =
  if t.null then fresh t ~origin
  else
    let id = t.next_id + 1 in
    (* "@c<id> soli <lits> ;" (D-0145). *)
    let b = line_buf t in
    (match !e2e_soli with
    | None -> add_label b id
    | Some _ ->
        Text.string b "@O[c";
        Text.int b id;
        Text.string b "] ");
    Text.string b "soli ";
    add_lits b lits;
    Text.string b " ;";
    put_line t;
    Option.iter (fun f -> line t "%s" (f id)) !e2e_soli;
    let id = fresh t ~origin in
    forget t id;
    if t.audit then
      Itbl.replace t.objective id { origin = (fun () -> origin); level = t.level };
    id

(* Objective update (M5). [`Diff] gives the change, [`New] the whole new objective.
   Nothing in lib/ or bin/ calls it: branch and bound emits no `obju` (M5-T1), and
   test_proof.ml asserts that no run can reach it. *)
let objective_update t ~origin kind terms =
  if t.null then fresh t ~origin
  else
    let body =
      String.concat " "
        (List.map (fun (a, l) -> Printf.sprintf "%+d %s" a (Lit.to_string l)) terms)
    in
    (* Already `;`-terminated, so 3.0 needs no second one -- but 3.0 does demand an
       explicit subproof for the proofgoals an objective update raises ("Proofgoal #1
       could not be autoproven"), which this does not emit. M5 territory; recorded in
       D-0023 as measured-and-not-solved rather than left to be discovered. *)
    let id = t.next_id + 1 in
    line t "%sobju %s %s ;" (label_for t id)
      (match kind with `New -> "new" | `Diff -> "diff")
      body;
    fresh t ~origin

(* ----------------------------- audit ------------------------------------- *)

exception Audit_failed of string

let () =
  Printexc.register_printer (function
    | Audit_failed r -> Some ("proof audit failed (invariant I-X2)\n" ^ r)
    | _ -> None)

let audit_report t =
  let b = Buffer.create 256 in
  let ids = live_ids t in
  Buffer.add_string b
    (Printf.sprintf "proof audit: %d constraint id(s) never deleted (invariant I-X2)\n"
       (List.length ids));
  List.iter
    (fun id ->
      let origin =
        if t.keep_live then
          match Itbl.find_opt t.live id with Some o -> o | None -> origin_not_kept
        else origin_not_kept
      in
      let level =
        match Itbl.find_opt t.tags id with Some l -> string_of_int l | None -> "?"
      in
      Buffer.add_string b
        (Printf.sprintf "  id %d from %s (level %s)\n" id (origin ()) level))
    ids;
  Buffer.contents b

let check_audit t =
  if t.audit && live_ids t <> [] then
    (* No printing here: the exception carries the report and has a printer, so a
       solver that lets it escape still shows it, and a test that expects it is not
       forced to swallow stderr. *)
    raise (Audit_failed (audit_report t))

(* --------------------------- conclusion ---------------------------------- *)

type verdict =
  | Sat of Lit.t list
    (* The satisfying assignment. It is logged with [sol] and the conclusion is the
       bare [conclusion SAT]; [] skips the [sol] and relies on one logged earlier.

       Not the inline [conclusion SAT : <assignment>] form, and that is M1-T18's
       finding rather than a style preference. The assignment we have is over the
       *model* variables only -- the order-encoding families of the FlatZinc
       variables. The .opb also carries encoding auxiliaries (the [_neN] selectors of
       PROOF-FORMAT section 3), and nothing in the solver knows what they should be.
       veripb 3.0.2 does not propagate it -- "the solution given for the conclusion is
       not propagated" -- and reads every unmentioned variable as false, so a model
       needing a selector true has its honest proof REJECTED.
       test/models/ne_conflict_sat.fzn is such a model, and was the single point on
       which the 2.2.2 this project used to check against disagreed (D-0046 retired it;
       the finding is why this form is not used).

       A solution logged with [sol] *is* propagated. Measured, not argued:
       the checker's own hint says "if the solution should be propagated, then log
       the solution inside the proof". [solx] is not an alternative -- 3.0.2 refuses
       it outside a preserved set. *)
  | Unsat of cid option
    (* The id of the derived contradiction. [None] makes the checker search the
       database for one -- accepted, but it is work we can spare it, and under the
       audit an undeleted contradiction id would fail I-X2 anyway. *)
  | Bounds of {
      lower : int option;
      (* [None] is INF, the same convention [upper] uses, and it is the ONLY conclusion
         available for an infeasible optimisation problem. `conclusion UNSAT` is not:
         3.0.2 refuses it outright over a formula that carries a `min:` line, and names
         the replacement itself -- "'conclusion UNSAT' can only be used without an
         objective. Use 'conclusion BOUNDS INF INF' for infeasible optimization
         problems." Measured 2026-09-21 (M5-T2). *)
      lower_id : cid option; (* the constraint that establishes the lower bound *)
      upper : int option; (* None is INF: no solution was found *)
      upper_assignment : Lit.t list;
    }
  | No_conclusion
(* `conclusion NONE`: the run was stopped (--time-limit, M6-T9) and claims nothing
   (M6-T12 made it a verdict of its own, so a stopped search concludes in one call).
   veripb 3.0.2 accepts it as "VERIFIED NO CONCLUSION". It cites no id, so it discharges
   nothing: the caller retires what is live first, and the I-X2 audit then runs exactly as
   it does for a finished run. *)

(* [output NONE] is required by the checker before [conclusion]; the doc's rule table
   does not mention it. NONE is the honest guarantee: we do not emit an output
   formula, so we claim nothing about one. *)
let conclusion ?(output = "NONE") ?(audit = true) t v =
  (* [sol] first: it is a derivation rule and [output] must be the line immediately
     before [conclusion] (SPEC section 4.3).

     EVERY [Sat], including one with no literals (M7-T6, D-0070). The [_ :: _] guard this
     line used to carry was a mechanical carry-over from the shape M1-T18 replaced --
     [Sat [] -> "conclusion SAT"] against [Sat lits -> "conclusion SAT : <lits>"], where
     the empty case meant "no assignment to inline" and skipping it was right. It was
     not right for [sol]: `conclusion SAT` REQUIRES a logged solution, so the empty case
     emitted a conclusion resting on nothing and 3.0.2 refused the whole proof with "No
     solution has been logged in the proof and no solution has been given in the
     conclusion". It is reachable from a model that declares no variables, which is two
     of the three corpus rejections D-0068 measured.

     It is not the other reading -- an empty assignment on a NON-EMPTY model, where a
     bare `sol ;` would be a wrong line rather than a missing one. [Search.solve] builds
     these literals with [Encoding.assignment_lits] over the assignment of EVERY store
     variable, so the list is empty exactly when the encoding has no variables, which is
     exactly when the .opb has none either and the empty assignment is the complete one.
     test/unit/test_proof.ml's control lane asserts the non-empty side rather than
     leaving that as an argument. *)
  (* The null writer has nothing to end, nothing to flush and nothing
     to audit; it only stops accepting rules, as a finished proof does. *)
  if t.null then t.finished <- true
  else (
    (* the trace-line pool's dormant lines (D-0386) *)
    flush_pool t;
    (* The three lines are one step to an interruption (M6-T24), which then finds
       [finished] set and has nothing left to write. *)
    enter t;
    (* D-0313: a SAT answer keeps its header and drops the search's lines, when the host
       asked ([solution_only]). Inside [enter], so that an interruption cannot land
       between the cut and the three lines that end the proof. *)
    (match (v, t.sat_truncate) with
    | Sat _, Some cut when t.header_end >= 0 ->
        flush t.oc;
        (* A file that cannot be cut (a pipe, a device) keeps every line, and `sol`
           follows them as it did before D-0313. *)
        if cut t.header_end then seek_out t.oc t.header_end
    | _ -> ());
    (match v with Sat lits -> solution t lits | _ -> ());
    rule t (Printf.sprintf "output %s" output);
    (match v with
    | Sat _ -> rule t "conclusion SAT"
    | No_conclusion -> rule t "conclusion NONE"
    | Unsat None -> rule t "conclusion UNSAT"
    | Unsat (Some id) ->
        rule t (Printf.sprintf "conclusion UNSAT : %s" (cite t id));
        discharge t id
    | Bounds { lower; lower_id; upper; upper_assignment } ->
        let b = Buffer.create 64 in
        Buffer.add_string b
          (match lower with
          | None -> "conclusion BOUNDS INF"
          | Some l -> Printf.sprintf "conclusion BOUNDS %d" l);
        (match lower_id with
        | Some id ->
            Buffer.add_string b (Printf.sprintf " : %s" (cite t id));
            discharge t id
        | None -> ());
        Buffer.add_string b
          (match upper with None -> " INF" | Some u -> Printf.sprintf " %d" u);
        if upper <> None && upper_assignment <> [] then
          Buffer.add_string b (Printf.sprintf " : %s" (lits_to_string upper_assignment));
        rule t (Buffer.contents b));
    rule t "end pseudo-Boolean proof";
    t.finished <- true;
    (* The one write to [t.oc] that is not a line (see the emission clock's list): it is
       where the buffered proof actually reaches the kernel, so on a proof of any size it
       is the single largest emission cost in the whole of [search]. It bypasses [line] by
       construction and is accumulated here rather than left out. It adds no line, so
       [emit_lines] does not move. *)
    (if not !emit_clock then flush t.oc
     else
       let t0 = emit_now () in
       flush t.oc;
       emit_us := !emit_us + (emit_now () - t0));
    leave t;
    if audit then check_audit t)

(* D-0313: ask that a [Sat] conclusion cut the proof back to its header (the module
   header has the argument). [truncate n] shortens the file under the writer's channel to
   [n] bytes and returns [true], or returns [false] when that file cannot be cut, and the
   proof is then the full one. The writer flushes before it and seeks after it. A null
   writer ignores the request. *)
let solution_only t ~truncate = if not t.null then t.sat_truncate <- Some truncate

(* The conclusion of a run that was stopped (M6-T24, D-0225): `BOUNDS <floor> <best>` on
   an optimisation run, `BOUNDS <floor> INF` when it has no incumbent yet, and NONE on a
   satisfaction run, which stops at its first solution and so has nothing in hand. The
   lower bound cites no id: the .opb implies it. *)
let interrupted_verdict t =
  match t.stop_verdict () with
  | Nothing_known -> No_conclusion
  (* Under --e2e the proof is checked against CakeML's .opb, whose objective is over its
     own bits. That the declared floor is implied THERE has not been established, so
     nothing is claimed. *)
  | Floor_and_incumbent _ when Option.is_some !e2e_soli -> No_conclusion
  | Floor_and_incumbent { floor; incumbent } ->
      (* THE FLOOR OVER AN EMPTY MODEL (D-0285). The floor is the objective's declared
         bound, so `obj >= floor` is TRIVIAL (its literals have non-negative
         coefficients and the constant is the floor). veripb checks an unhinted lower
         bound by looking for a constraint of the database that syntactically implies
         it, and a trivial constraint is implied by any one, but by none when the
         database is EMPTY: `f 0`, then nothing derived or everything derived deleted
         (conclude_stopped). That is a model with no row at all, e.g. `solve minimize X`
         with X declared `4..4` and nothing else, whose .opb is `min: +4 ;`; veripb 3.0.2
         rejected its `conclusion BOUNDS 4 INF` (the fuzz `limit` stream, D-0278 section
         6). So with no model row the floor cites a line of its own, `rup >= 0`, the
         trivial constraint, which the conclusion discharges: it claims nothing the
         checker has to take on trust, and every proof with a model row is the bytes it
         was. *)
      let lower_id =
        if t.n_model = 0 && not t.null then
          Some
            (rup t ~origin:"D-0285: the trivial constraint the floor cites (no model row)"
               (Opb.ge [] 0))
        else None
      in
      Bounds { lower = Some floor; lower_id; upper = incumbent; upper_assignment = [] }

let set_stop_verdict t f = t.stop_verdict <- f

(* Whether the proof records a solution of an optimisation run, i.e. whether a stopped run
   has an answer to return. Not read off [interrupted_verdict], which claims nothing under
   --e2e. *)
let has_incumbent t =
  match t.stop_verdict () with
  | Floor_and_incumbent { incumbent = Some _; _ } -> true
  | Floor_and_incumbent { incumbent = None; _ } | Nothing_known -> false

(* End the proof where it stands. I-X2 is not audited: the live ids of the interrupted
   branch are not deleted, and the checker does not ask for it. The caller must be
   [idle], or come through [when_idle]. Idempotent, and nothing to do for a proof that
   has already ended.

   WHERE THE PROOF IS A FUNCTION OF ITS INPUTS, AND WHERE IT IS NOT (D-0264). The .pbp is a
   function of the binary, the input and the options for a run that ends on its own or at
   BAGUETTE_NODE_LIMIT: same bytes under any GC setting, address layout or machine load
   (measured on two Challenge instances under seven runtimes, and what
   scripts/check_determinism.sh checks on four corpus instances). A run that comes here
   from an ASYNCHRONOUS stop (--time-limit, SIGTERM, SIGINT, SIGXCPU, the heap budget of
   --max-heap-mb) is cut wherever the stop found the writer, often inside a node's trace,
   so its proof is that same deterministic prefix, then a cut point that moves from run to
   run, then this function's ending. Each such proof is valid; none is reproducible, and
   the `limit:` line says which kind of stop it was (`fired=`, `signal=`, `killed
   signal=heap-budget`). Comparing two of them byte for byte measures the clock. *)
let conclude_interrupted t =
  if not t.finished then conclusion ~audit:false t (interrupted_verdict t)

(* The internals the unit tests reach (the interface says so). *)
module For_tests = struct
  let create_hooked = create_hooked
  let without_reuse = without_reuse
  let cite = cite
  let live_count = live_count
  let objective_ids = objective_ids
  let rule = rule
  let tag_of = tag_of
  let strip_label = strip_label
  let rule_body = rule_body
  let level_of_line = level_of_line
  let opens_level = opens_level
  let rup_clause = rup_clause
  let solution = solution
  let solution_excluding = solution_excluding
end
