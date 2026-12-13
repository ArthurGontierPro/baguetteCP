(* pb: a pseudo-Boolean inequality over ORDER LITERALS, propagated by slack,

     a_1 l_1 + ... + a_n l_n  >=  b,     every a_i >= 1

   where each l_i is an order-encoding atom [x >= k] at a polarity (the order encoding's
   ladder of literals per variable, D-0028, docs/PROOF-FORMAT.md section 3), so
   `~[x >= k]` is `x <= k - 1`. Its instances are LEARNED rows ([Learned_pb], at the
   bottom) and, at degree 1, every clause of lib/core/prop/clause.ml.

   Consistency level: BOUNDS ([consistency] below). See "Consistency level" below: the
   declaration is honest and the section says exactly what is left on the table.
   Governed by docs/SPEC.md 3.2 (consistency levels) and 3.3 (explanations). Proof shape:
   every forcing and every conflict is one `rup` of a clause over the row's falsified
   literals, RUP in one step against the row already on the page. The family is
   [Single_row] in the I-X10 classification table of test/unit/test_trace.ml (a pruning
   that follows from one constraint, whose trace line is RUP with nothing derived ahead
   of it); the ladder rows the checker also uses are the variable's own encoding, not a
   second constraint.

   ---------------------------------------------------------------------------
   A SOLVING-side object (D-0054)
   ---------------------------------------------------------------------------

   The premise, from D-0054, is one sentence: **a PB line for proof logging and a PB
   explanation for solving are different objects.** The first must be sound, complete
   and CITABLE; the second must be USEFUL TO PROPAGATION. This module is the second, and
   it was the first of its kind in this tree (M2-L13).

   [Propagator.pb_row] is explicitly the proof object and its own comment says so: it
   requires [r_cid] because "a row nobody can cite is a row no [pol] can be built from",
   and it is "emphatically not a function of the store because it reads live domains" --
   it is frozen at DECLARED bounds, because "a row that moved with the search would
   break I-X6" (an explanation reads a snapshot, never live domains). Both properties are
   correct for proof logging and disqualifying for propagation, because propagation
   strength lives in the LIVE domain at the moment of the pruning.

   **This module reads live domains, and that is the entire point.** [status] below reads
   the live domain on every call. Nothing here is frozen except the DECLARED bounds each
   atom carries, which are the .opb's ladder width and not a search state -- exactly the
   freeze lib/core/learned.ml's "Why the [Linear.t] is built here" argues for, for the
   same reason. The proof row stays static and citable; this object moves.

   This module instantiates from [Learned.t] terms directly. Before it, a learned row
   reached propagation only if [Learned.to_linear_row] could read it back as an integer
   linear row for [Linear], an ALGEBRAIC IDENTITY OVER THE DECLARED BOX. D-0050 called
   that "the right predicate used as the wrong gate", and D-0054 named why: a proof-side
   test doing a solving-side job. M2-L13 removed it from the propagation path; the
   predicate survives only as the MEASURED counter [Search.n_pb_converts] that
   bin/main.ml labels "MEASURED ONLY".

   ---------------------------------------------------------------------------
   [Clause] is the degree-1 case, and it is the SAME CODE
   ---------------------------------------------------------------------------

   [Clause] has no propagator of its own: its [t] IS this [t], its [make] and [of_lits]
   build one with every coefficient 1 and degree 1, and its [propagate] is this
   [propagate]. D-0044 fixed the learned object as a PB inequality with the clause as its
   degree-1, unit-coefficient case, and sharing the code makes that relationship
   structural instead of asserted. lib/core/prop/clause.ml already refused "a second
   implementation to keep in step" for [Array_bool_or]; the refusal applies here with
   more force.

   The degree-1 arithmetic falls out rather than being special-cased, which is the check
   that the generalisation is the right one. With every a_i = 1 and b = 1, the four cases
   a clause propagator distinguishes (the arms of the clause module's former survey, in
   brackets) are:

     - some literal satisfied: slack = |sat| + |open| - 1 >= 0 and a forcing needs
       1 > slack, i.e. slack = 0 with an open literal, which cannot happen while a
       literal is satisfied. Nothing fires ([Satisfied]).
     - two or more open, none satisfied: slack = |open| - 1 >= 1, and 1 > 1 is false.
       Nothing fires ([Two_open]).
     - exactly one open: slack = 0 and 1 > 0, so that literal is forced: unit
       propagation ([Units [l]]).
     - none open, none satisfied: slack = -1 < 0, conflict ([Units []]), including the
       opposite-direction HOLE case its header describes (`x >= 3 \/ x <= 1` with x at
       [2,2]).

   The explanations coincide too, and byte-identically: see [reason_clause] below.

   ---------------------------------------------------------------------------
   The rule, and why each pruning is RUP against the row on the page
   ---------------------------------------------------------------------------

   Let F be the literals FALSIFIED by the live domains and

     slack  =  ( sum of a_i over i not in F )  -  b.

     - slack < 0: the constraint is violated. Conflict.
     - any OPEN l_i with a_i > slack is forced true.

   Both are the textbook counter/slack rule (Elffers & Nordstrom, IJCAI 2018, and
   RoundingSat as Koops et al. (CP 2025) describe it; the literature review is in
   docs/DECISIONS.md D-0044).
   lib/core/reduce.ml's header already states its solving-side half -- "reduce the reason
   so the resolvent stays CONFLICTING" -- and confines it to the analysis; this is the
   same criterion at the other end of the pipeline.

   The PROOF OBLIGATION IS UNCHANGED and was already discharged before this module
   existed: the learned row is on the page as a stated line with its [pol] derivation
   behind it (lib/core/learned.ml's [introduce], lib/core/pb_analysis.ml's). Nothing
   here writes a new proof shape. What it writes is the [rup] every pruning in this
   solver writes, and the one-step RUP argument is:

     a forcing of l_i emits the clause  l_i \/ ( \/_{j in F} l_j ).  Negate it: l_i and
     every l_j in F are false, so the largest the left-hand side can reach is
     (slack + b) - a_i, which is < b because a_i > slack. The row is violated outright,
     so the checker finds the contradiction with no search at all.

     a conflict emits  \/_{j in F} l_j.  Negate it: the left-hand side is at most
     slack + b < b. Violated outright, again in one step.

   That is the same shape lib/core/prop/clause.ml already relies on, which is what
   D-0044's "the clause is the degree-1 case" has to mean on the proof side as well.

   **F is a SNAPSHOT taken at the top of the pass**, and the explanation of every
   forcing in that pass names that same F. It stays valid even if an earlier forcing in
   the same pass falsifies a further literal, because the argument above only needs the
   negated clause to violate the row, and a smaller F makes the bound on the left-hand
   side larger, not smaller. I-X6's snapshot discipline, met by construction.

   ---------------------------------------------------------------------------
   Consistency level: BOUNDS
   ---------------------------------------------------------------------------

   Forcing `x >= v` true moves [lo]; forcing it false moves [hi]. Those are the only two
   mutators this module calls, so it can only ever move bounds. It cannot punch an
   interior hole: that would need [Store.remove], a hole the row's own trace line does
   not unit-propagate (I-X10), and D-0052 (a clause over order literals is a widening of
   bool_clause, at BOUNDS) decided that the clause row does not reach for it.

   BOUNDS is also the honest level for a second reason that is about PB and not about
   holes: **the slack rule is not domain consistent even over the literals it does
   mention.** A single row knows nothing about the LADDER constraints that tie
   `[x >= 4]` to `[x >= 3]` (they are separate rows of the .opb, D-0028), which is
   precisely the observation lib/core/pb_analysis.ml's [Postcondition_failed] section
   makes about the same arithmetic on the analysis side. So a row can fail to force a
   literal that the row PLUS the ladder would force. That is a weaker propagator, not an
   unsound one, and BOUNDS claims no more than it delivers.

   [Clause.Bool_clause] still declares DOMAIN, still correctly, on the same [0, 1]
   precondition its [make] checks -- see clause.ml. An instance built here gets BOUNDS.

   ---------------------------------------------------------------------------
   No state across calls, and no watched literals on a PB row
   ---------------------------------------------------------------------------

   [propagate] relies on nothing an earlier call computed: every pass recomputes the
   slack from the live domains. [t] has no [mutable] field; its [scan] is written by
   [quiet] and read in the same run by lib/core/prop/clause.ml's learned clause, to move
   its watches. A cached slack updated on the trail is refused, because a cached counter
   that the trail does not undo is the classic way a backtracking PB solver becomes
   unsound in a way no proof check catches: the wrong slack yields a pruning whose `rup`
   is still valid for the F it names.

   Watched literals exist only for the degree-1 case. D-0052 had refused them as the
   first search-dependent mutable propagator state outside [Store]'s undo trail; M6-T20
   (D-0104) gave the learned CLAUSE two watches ([Clause.Learned_clause]), because an
   advisor (I-P7) may answer for a wake it drops. For a learned PB row, M20-pernode-T4
   (D-0208) measured the watched alternative and did not take it. A WITNESS of quiet (a
   few non-false literals whose sum, minus its largest (variable, polarity) group, reaches
   the degree; re-read at every run, so a choice and not a cached number) is exact and
   keeps the run order, but on costas and mknap the learned rows sit so close to
   propagating that a witness needs 60 to 70 % of the row and exists after fewer than half
   of the passes, and building it cost more than it saved: +20 and +24 % instructions at 3
   000 nodes. What was taken instead is the exact early exit of [pass] ([snapshot]'s
   [max_open]): one walk instead of three for a run that forces nothing, which is almost
   every run of a learned row.

   ---------------------------------------------------------------------------
   The pass's working memory is not state
   ---------------------------------------------------------------------------

   A pass runs over a [layout] built once per row, on its first pass ([t.layout] is
   lazy, so a row [quiet] always answers never builds one): each term's (variable,
   polarity) GROUP, and each group's terms strongest threshold first. With it
   [effective] is one walk per group and the strongest forceable threshold one slot per
   group, so a pass is O(row) and allocates nothing unless it prunes or conflicts.
   Before it, a pass allocated its whole survey (a list of (term, status) pairs, from 12
   terms a hash table of groups, and a [List.exists] per forceable term to keep the
   strongest), quadratic in a group on a row lifted onto ladder rungs; the complexity
   inventory measured the learned PB rows at 73 % of a no-proof node on 2011
   cyclic-rcpsp (D-0140, item E3), and M11-complexity-T3 (D-0142) built the layout.

   A pass also needs three SCRATCH arrays (the statuses, the effective coefficients and
   the per-group strongest threshold). They are mutable memory, and module-level: one set,
   [scratch], shared by every row and grown to the longest (a set per row cost 15 % of the
   peak memory of a 40 000-node run, one learned clause per conflict). It is not state in
   the sense above, and the argument is short: every pass WRITES every cell it will read
   before it reads it (all statuses first, then every term's effective coefficient and
   every group's slot), so nothing one pass leaves there is ever read by another. A cached
   slack is refused because a later call relies on a number an earlier call computed under
   domains the trail has since undone; here no call relies on any number from an earlier
   call. And two passes never overlap, whatever rows they belong to: a pass calls nothing
   that runs a propagator ([assign] only moves the store, which wakes nobody until the
   engine walks the trail after the run), it recurses into [propagate] only once it is
   past its last read, and the solver runs one propagator at a time on one domain. *)

module Lit = Baguette_proof.Lit

(* One order-encoding atom at a polarity:

     [positive = true ] : the literal is  x >= k
     [positive = false] : the literal is  x <= k - 1

   [name] is frozen at construction -- nothing renames a variable and an explanation
   should not have to hold the store to spell itself out. [decl_lo] / [decl_hi] are the
   DECLARED bounds, which is what [Reason] needs to decide whether a fact materialises to
   a literal at all (a fact at its declared bound is the constant true and drops out;
   reasons as declarative facts are D-0026, built by M2-T8); they come from the ENCODING
   and not from the store, because an instance built mid-search would otherwise freeze a
   narrowed box as the declared one. lib/core/learned.ml says this at length for the same
   hazard. *)
type atom = {
  x : Var.t;
  name : string;
  positive : bool;
  k : int;
  decl_lo : int;
  decl_hi : int;
}

(* A strictly positive coefficient on an atom. [of_terms] establishes the sign; a
   [Learned.t] has already normalised to positive coefficients ([Learned.make] absorbs a
   negative one by negating its literal), so the invariant arrives rather than being
   imposed here. *)
type term = { coeff : int; a : atom }

(* The status of one literal under the live domains, as [status] below reads it. *)
type status = Sat_lit | Unsat_lit | Open

(* The pass's LAYOUT, built once per row on its first pass (item E3 (a) of the
   complexity inventory D-0140, built by M11-complexity-T3, D-0142). Since D-0226 the
   terms themselves are the row's flat arrays ([t] below), so the layout holds only what
   is derived from them:

     [groups]  [None] when no two terms share a (variable, polarity), which is every
               clause [Learn.minimise] produced: then term [i] is group [i] alone.
               Otherwise the GROUPS, the terms [effective] can add for one another:
       [gid]     each term's group, numbered by first occurrence;
       [dom]     every term index, group after group, each group in DOMINANCE order:
                 strongest threshold first (the largest [k] in a positive group, the
                 smallest in a negative one), ties by term index;
       [gfirst]  group [g] is [dom.(gfirst.(g))] .. [dom.(gfirst.(g + 1) - 1)].
       [gk]      the threshold of the term at each position of [dom] (D-0328);
       [gcum]    the coefficients summed along [dom]: [gcum.(p)] is the sum over positions
                 [0 .. p - 1], so a run of positions is two reads (D-0328);
       [gvar]    each group's variable, and [gpos] its polarity (D-0328).

   The working memory of a pass is not here but in [scratch] below, shared by every row:
   see the header's "The pass's working memory is not state". *)
type groups = {
  gid : int array;
  dom : int array;
  gfirst : int array;
  gk : int array;
  gcum : int array;
  gvar : Var.t array;
  gpos : bool array;
}

type layout = { groups : groups option; plain : bool; cbound : int }

(* [cbound] (D-0328) bounds every [max_open] a [snapshot] of this row can find: the largest
   coefficient when no two terms share a group, else the largest total of a group;
   [max_int] when the row is not [plain]. *)
(* [plain] says that no partial sum of the slack can overflow ([-degree] plus any subset
   of the coefficients, all of which are >= 1), so [snapshot] adds with [+] where
   [Checked.add] could never have raised (M20-pernode-T4, D-0208). False when the whole
   coefficient sum, or that sum minus a negative degree, does not fit. *)
let plain_sums (coef : int array) degree =
  let total = ref 0 and fits = ref (degree > min_int) in
  Array.iter
    (fun c -> if !total > max_int - c then fits := false else total := !total + c)
    coef;
  !fits && (degree >= 0 || !total <= max_int + degree)

(* [xv], [kv] and [pv] are the row's variables, thresholds and polarities (the arrays of
   [t] below, which is not defined yet). *)
let layout_of ~coef ~(xv : Var.t array) ~kv ~pv degree : layout =
  let plain = plain_sums coef degree in
  let n = Array.length coef in
  let positive i = Bytes.unsafe_get pv i <> '\000' in
  let key i = (2 * Var.to_int xv.(i)) + if positive i then 1 else 0 in
  let ids = Hashtbl.create (Int.max 1 n) in
  let gid = Array.make n 0 and ng = ref 0 in
  for i = 0 to n - 1 do
    match Hashtbl.find_opt ids (key i) with
    | Some g -> gid.(i) <- g
    | None ->
        Hashtbl.add ids (key i) !ng;
        gid.(i) <- !ng;
        incr ng
  done;
  if !ng = n then
    {
      groups = None;
      plain;
      cbound = (if plain then Array.fold_left Int.max 0 coef else max_int);
    }
  else
    let dominance i j =
      let c = Int.compare gid.(i) gid.(j) in
      if c <> 0 then c
      else
        let ki = kv.(i) and kj = kv.(j) in
        let c = if positive i then Int.compare kj ki else Int.compare ki kj in
        if c <> 0 then c else Int.compare i j
    in
    let dom = Array.init n Fun.id in
    Array.sort dominance dom;
    let gfirst = Array.make (!ng + 1) n in
    for p = n - 1 downto 0 do
      gfirst.(gid.(dom.(p))) <- p
    done;
    let gk = Array.map (fun i -> kv.(i)) dom in
    let gcum = Array.make (n + 1) 0 in
    if plain then
      for p = 0 to n - 1 do
        gcum.(p + 1) <- gcum.(p) + coef.(dom.(p))
      done;
    let gvar = Array.init !ng (fun g -> xv.(dom.(gfirst.(g)))) in
    let gpos = Array.init !ng (fun g -> positive dom.(gfirst.(g))) in
    let cbound =
      if not plain then max_int
      else
        let m = ref 0 in
        for g = 0 to !ng - 1 do
          let tot = gcum.(gfirst.(g + 1)) - gcum.(gfirst.(g)) in
          if tot > !m then m := tot
        done;
        !m
    in
    { groups = Some { gid; dom; gfirst; gk; gcum; gvar; gpos }; plain; cbound }

(* A term's group: its index when every group is a single term. *)
let group w i = match w.groups with None -> i | Some g -> g.gid.(i)

(* The pass's working memory, one set for every row (the header's "The pass's working
   memory is not state"), grown to the longest row seen:

     [st]      the snapshot F: every term's status at the top of the pass;
     [eff]     every term's ladder-effective coefficient under that snapshot;
     [gbest]   per group, the strongest threshold among its forceable terms. *)
type scratch = {
  mutable st : status array;
  mutable eff : int array;
  mutable gbest : int array;
  mutable n_open : int;
      (* How many terms [snapshot] found open, written by every [snapshot]. *)
  mutable osum : int array;
      (* Per group, the sum of its OPEN coefficients, written by every [snapshot]. *)
  mutable max_open : int;
      (* The largest [osum] of the snapshot, or [max_int] when a group's open sum would
         not fit (then the fast exit of [pass] is not taken). *)
  mutable last_slack : int;
      (* The slack of the last [pass]'s snapshot, beside its [max_open]: what
         BAGUETTE_PB_WAKE=slack keeps of a learned row's run (D-0300). Written by every
         [pass], read only right after the [propagate] that wrote it. *)
}

let scratch =
  {
    st = [||];
    eff = [||];
    gbest = [||];
    n_open = 0;
    osum = [||];
    max_open = 0;
    last_slack = 0;
  }

let ensure_scratch n =
  if Array.length scratch.st < n then (
    let m = Int.max n (2 * Array.length scratch.st) in
    scratch.st <- Array.make m Open;
    scratch.eff <- Array.make m 0;
    scratch.gbest <- Array.make m 0;
    scratch.osum <- Array.make m 0)

(* What [quiet]'s walk found, kept for the learned clause's watch move
   (lib/core/prop/clause.ml, [Learned_clause.propagate]; item E2 (a) of the complexity
   pass, D-0142). When [quiet] answers [true], [f1] and [f2] are the indices of the FIRST
   TWO non-false literals; when it answers [false] they mean nothing. [quiet] writes both
   before it can answer [true], so, like the layout's scratch, the record carries nothing
   from one call to the next. *)
type scan = { mutable f1 : int; mutable f2 : int }

(* THE ROW IS FLAT. One array per field, indexed by term, and no record per term
   (M21-memory-T3, D-0226, the learned-row layout): [coef] the coefficient, [xv] the
   variable, [kv] the threshold [k], [pv] the polarity (a byte, ['\001'] for `x >= k`,
   ['\000'] for `x <= k - 1`), [dlo] and [dhi] the declared bounds, [lits] the proof
   literal. Until D-0226 a term was a [term] record over an [atom] record, held in a list,
   again in an array, again in the layout, beside a list of its literals: about 230 bytes
   per term on the 64-bit heap (measured in D-0218 section 5, where the heap goes), for 49
   here. [atom] and [term] above stay as the CONSTRUCTION and test view of a term
   ([atom_at], [terms]); nothing in a pass reads one.

   [lits] holds the literal each term was BUILT FROM when it came as one ([of_terms]), so
   a learned row and its propagator share their literals rather than each holding a copy;
   a literal's name is read off it ([name_at]). [expl_all] is the clause over all of them
   -- built once at construction, as before. It is not "the explanation": for a general
   row the explanation of a pruning is the SUBSET clause [reason_clause] builds. It is
   kept because in the degree-1 case that subset is always the whole thing, and
   lib/core/justify.ml memoises on PHYSICAL identity, so handing back the same value lets
   one clause emit one [rup] per decision level instead of one per pruning. That is the
   property lib/core/prop/clause.ml's header claims and this module has to keep. It is
   also why it is not simply made lazy: [Explanation.clause] answers with the written node
   of the same content when there is one (hash-consing), so WHEN it is built decides which
   node it is, and building it later would change the proof. It is deferred only in the
   state where building it now would answer a fresh node anyway (rule 3 of "WHAT A ROW
   KEEPS" below, D-0273). *)
type t = {
  degree : int;
  n_terms : int;
  coef : int array;
  xv : Var.t array;
  kv : int array;
  pv : Bytes.t;
  dlo : int array;
  dhi : int array;
  lits : Lit.t array;
  mutable expl_all : Explanation.t;
      (* [unbuilt] until [expl_all] builds it, when it could be deferred (see "WHAT A ROW
         KEEPS" below); read through [expl_all], never directly. *)
  scan : scan;
      (* [quiet]'s finding; lib/core/prop/clause.ml's learned clause reads it to move its
         watches. *)
  mutable layout : layout;
      (* The pass's layout, built on the first pass (the header's "The pass's working
         memory is not state"); [no_layout] until then, read through [layout]. *)
}

(* ------------------------------------------------------------------ WHAT A ROW KEEPS

   M21-memory-T3 (D-0273). A model clause is the commonest object of a large model (5 M
   `bool_clause` instances on gt-sort n7, 3.5 M two-literal clauses from array_bool_and on
   rcpsp-wet-diverse), and a two-literal one held 96 words (768 bytes) where its content is
   four. Four rules take it to about half, each invisible to everything that reads a row:

   1. A per-term array whose every entry is 0, or every entry is 1, of length at most
      [shared_max], is ONE shared array per (constant, length) ([const_array]): a clause's
      [coef] and [kv] (all 1), and over 0-1 variables its [dlo] (all 0) and [dhi] (all 1).
      Nothing writes a row's arrays after [finish], so sharing them is unobservable.
   2. The literals a row builds itself ([of_atoms]: every clause) at threshold 1, `x >= 1`
      and `x <= 0`, are ONE value per (variable, polarity) of the store ([interned]). A
      literal is an immutable value compared by structure, so sharing it is unobservable;
      it was two blocks of three words per occurrence.
   3. [expl_all] is built at its first use rather than at [finish] WHEN
      [Explanation.built_is_identity ()] holds at [finish] (the compile: nothing has been
      written, so [Explanation.clause] would answer a fresh node), as the node it would
      have been ([Explanation.fresh_clause] over the same literals in the same order); a
      row made later (a learned row, while lines exist) builds it at [finish], as before.
      See the paragraph on [t] above for why the time of the build matters otherwise.
   4. [layout] is a field set on the first pass instead of a [Lazy.t] holding a closure
      over five arrays (ten words per row, most rows being clauses that [quiet] answers
      and never build one).

   What it costs in clarity: [expl_all] and [layout] are read through their accessors, and
   the two caches below are module state (keyed so that a stale entry is never read). *)

let shared_max = 64

let const_arrays =
  [| Array.make (shared_max + 1) [||]; Array.make (shared_max + 1) [||] |]

(* [n] copies of [c], shared when [c] is 0 or 1 and [n <= shared_max] (rule 1). *)
let const_array c n =
  if (c = 0 || c = 1) && n <= shared_max then (
    let a = const_arrays.(c).(n) in
    if Array.length a = n then a
    else
      let a = Array.make n c in
      const_arrays.(c).(n) <- a;
      a)
  else Array.make n c

(* The array [a], or the shared array of its constant when it is one (rule 1). *)
let share (a : int array) =
  let n = Array.length a in
  if n = 0 || n > shared_max then a
  else
    let c = a.(0) in
    if (c = 0 || c = 1) && Array.for_all (fun x -> x = c) a then const_array c n else a

(* Rule 2: `x >= 1` and `x <= 0` per variable of ONE store, the store being named by its
   [names] array (fixed at [Store.create], never written, so it identifies the store). A
   call for another store starts a new table; the literal answered is always equal to
   [Lit.ge name 1] or [Lit.le name 0], whichever table it comes from. *)
type interned = {
  mutable owner : string array;
  mutable ge1 : Lit.t array;
  mutable le0 : Lit.t array;
}

let none_lit = Lit.ge "" 0
let interned = { owner = [||]; ge1 = [||]; le0 = [||] }

let interned_lit (names : string array) x positive =
  if interned.owner != names then (
    interned.owner <- names;
    interned.ge1 <- Array.make (Array.length names) none_lit;
    interned.le0 <- Array.make (Array.length names) none_lit);
  let i = Var.to_int x in
  let tbl = if positive then interned.ge1 else interned.le0 in
  let l = tbl.(i) in
  if l != none_lit then l
  else
    let l = if positive then Lit.ge names.(i) 1 else Lit.le names.(i) 0 in
    tbl.(i) <- l;
    l

(* Rules 3 and 4: the placeholders, physically unique, and the accessors. *)
let unbuilt = Explanation.fresh_clause []
let no_layout = { groups = None; plain = false; cbound = max_int }

let expl_all t =
  if t.expl_all != unbuilt then t.expl_all
  else
    let e = Explanation.fresh_clause (Array.to_list t.lits) in
    t.expl_all <- e;
    e

let layout t =
  if t.layout != no_layout then t.layout
  else
    let w = layout_of ~coef:t.coef ~xv:t.xv ~kv:t.kv ~pv:t.pv t.degree in
    t.layout <- w;
    w

let name = "pb"

(* BOUNDS. The header's "Consistency level" section is the argument. *)
let consistency = Propagator.Bounds
let pb_lit a = if a.positive then Lit.ge a.name a.k else Lit.le a.name (a.k - 1)

(* Term [i]'s fields. [name_at] reads the name off the literal: an order literal is
   [Ge (name, k)] at either polarity (`x <= k - 1` is the negated [Ge (name, k)]), and
   only order literals are ever stored ([atom_of] declines the others). *)
let var_at t i = t.xv.(i)
let k_at t i = t.kv.(i)
let positive_at t i = Bytes.unsafe_get t.pv i <> '\000'

(* THE HOT READS (D-0226) skip the bounds check: every per-term array of a [t] has length
   [n_terms], built so by [finish] and never resized, and every index the walks below pass
   is a term index ([0 .. n_terms - 1] by its loop bound, by the layout's [dom], or by
   [quiet]'s [< n] tests). The flat layout made a term three array reads where it was one
   array read and three field loads, and the checks on them were measurable on QR48
   (+4 % instructions per node before this). They are written [Array.unsafe_get] at each
   site, never through a polymorphic helper: a helper's body is compiled for any array, so
   it would test for a float array on every read, which the typed site does not. *)
let coeff_at t i = t.coef.(i)

let name_at t i =
  match t.lits.(i).Lit.v with Lit.Ge (nm, _) | Lit.Eq (nm, _) | Lit.Bit (nm, _) -> nm

let atom_at t i =
  {
    x = t.xv.(i);
    name = name_at t i;
    positive = positive_at t i;
    k = t.kv.(i);
    decl_lo = t.dlo.(i);
    decl_hi = t.dhi.(i);
  }

(* The row as [term]s, for tests and for whoever wants to read it: built on each call. *)
let terms t = List.init t.n_terms (fun i -> { coeff = t.coef.(i); a = atom_at t i })

(* The filler of [finish]'s literal array: a constant the compiler places outside the heap
   (pb_analysis.ml's [filler], D-0191), overwritten before the array is read. *)
let lit_filler : Lit.t = { Lit.v = Lit.Ge ("", 0); positive = true }

(* From parallel lists, in term order: the coefficients, the atoms, and the literal each
   atom renders to.

   NO ARRAY HERE IS MADE FROM A YOUNG BLOCK (D-0348). [Array.of_list], [Array.map] and
   [Array.init] create their array with its first element as the initial value, and an
   array of more than 256 words made from a young block runs a whole minor collection
   first (D-0191: the runtime will not create that many major-to-minor pointers at once).
   The atoms and the literals of a learned row are young (the analysis has just built
   them), so before D-0348 every learned row of more than 256 terms forced a minor
   collection here, which promoted everything the search had live in a minor heap of 4 M
   words: on hrc exp1-1-5145 at 8 000 nodes without proof, 1 273 of the run's 1 367 minor
   collections and 177 M of its 180 M promoted words. The per-term arrays are therefore
   made from constants and filled in one walk over the lists. *)
let finish (coefs : int list) (atoms : atom list) (lits : Lit.t list) degree =
  let n = List.length atoms in
  let coef = Array.make n 0
  and xv = Array.make n (Var.of_int 0)
  and kv = Array.make n 0
  and dlo = Array.make n 0
  and dhi = Array.make n 0
  and pv = Bytes.make n '\000'
  and la = Array.make n lit_filler in
  List.iteri (fun i c -> Array.unsafe_set coef i c) coefs;
  List.iteri
    (fun i a ->
      Array.unsafe_set xv i a.x;
      Array.unsafe_set kv i a.k;
      Array.unsafe_set dlo i a.decl_lo;
      Array.unsafe_set dhi i a.decl_hi;
      if a.positive then Bytes.unsafe_set pv i '\001')
    atoms;
  List.iteri (fun i l -> Array.unsafe_set la i l) lits;
  {
    degree;
    n_terms = n;
    coef = share coef;
    xv;
    kv = share kv;
    pv;
    dlo = share dlo;
    dhi = share dhi;
    lits = la;
    expl_all =
      (if Explanation.built_is_identity () then unbuilt else Explanation.clause lits);
    scan = { f1 = -1; f2 = -1 };
    layout = no_layout;
  }

(* ------------------------------------------------------------------ construction *)

(* An order literal as an atom of this store, or [None].

   [None] for a [Lit.Eq] literal: the direct encoding is a set of 0-1 variables with no
   order to read a bound off (D-0019, D-0040: the solver stays on the order encoding), so
   a positive [Eq] would have to FIX a variable and a negative one would have to punch an
   interior hole. Both are outside what BOUNDS may claim and the second needs
   [Store.remove] (I-X10). [None] too for a name this store or this encoding does not
   know: the honest answer is to decline the whole instance rather than to guess a box. A
   1UIP cut and a PB row can both contain such a literal, so this is a case that really
   arises and is counted by
   the caller, not a defensive arm. *)
let atom_of store ~(decl : string -> (int * int) option) (l : Lit.t) : atom option =
  match l.Lit.v with
  | Lit.Eq _ | Lit.Bit _ ->
      None (* a bit is not a bound: decline (D-0130 section 7.5, the bits encoding) *)
  | Lit.Ge (nm, k) -> (
      match (Store.var_named store nm, decl nm) with
      | Some x, Some (lo, hi) ->
          Some { x; name = nm; positive = l.Lit.positive; k; decl_lo = lo; decl_hi = hi }
      | _ -> None)

(* The general entry: a PB row over proof literals, as [Learned.terms] hands it over.

   Coefficients must be strictly positive, which [Learned.make] guarantees; a
   non-positive one is dropped rather than accepted, because a zero term contributes
   nothing and a negative one would mean the caller skipped the normalisation and the
   row this instance propagates would not be the row on the page.

   [None] if any literal declines. Partial instantiation is not available: dropping a
   literal from a PB row makes it a DIFFERENT, stronger constraint, which is the one
   thing a learned instance must not be. (Dropping a literal from a CLAUSE is also
   strengthening -- same argument, which is why [Clause.of_lits] declined wholesale
   too.) *)
(* ONE RECORD PER LITERAL (D-0348). The literals of the rows [of_terms] makes (the learned
   rows) are kept in a table of this store, per variable, by threshold and polarity: the
   first row that names `x >= k` (or `x <= k - 1`) keeps the record it was handed, and every
   later row names that record instead of its own. A literal is an immutable value compared
   by structure (as [interned] above, rule 2), so which of two equal records a row holds is
   unobservable; a learned row's literals were six words each (the record and its [Ge]),
   about two fifths of a row's words on hrc exp1-1-5145, and every row learned over a
   variable repeats them. Only variables of declared width up to [lit_table_max] get a
   table (two cells a threshold, made when a row first names the variable); a literal
   outside the ladder, or of a wider variable, is kept as handed. *)
type lit_table = { mutable lt_owner : string array; mutable lt : Lit.t array array }

let lit_table = { lt_owner = [||]; lt = [||] }
let lit_table_max = 256

let shared_lit store (a : atom) (l : Lit.t) =
  let w = a.decl_hi - a.decl_lo in
  if a.k <= a.decl_lo || a.k > a.decl_hi || w > lit_table_max then l
  else
    let names = Store.names store in
    if lit_table.lt_owner != names then (
      lit_table.lt_owner <- names;
      lit_table.lt <- Array.make (Array.length names) [||]);
    let x = Var.to_int a.x in
    let cells =
      let c = Array.unsafe_get lit_table.lt x in
      if Array.length c = 2 * w then c
      else
        let c = Array.make (2 * w) lit_filler in
        lit_table.lt.(x) <- c;
        c
    in
    let i = (2 * (a.k - a.decl_lo - 1)) + if a.positive then 0 else 1 in
    let e = Array.unsafe_get cells i in
    if e != lit_filler then (
      Debug.check "D-0348: a shared literal is the literal it replaces" (fun () ->
          Lit.equal e l);
      e)
    else (
      cells.(i) <- l;
      l)

let of_terms store ~decl ~degree (raw : (int * Lit.t) list) : t option =
  let rec go cs atoms lits = function
    | [] -> Some (finish (List.rev cs) (List.rev atoms) (List.rev lits) degree)
    | (c, l) :: rest -> (
        if c <= 0 then go cs atoms lits rest
        else
          match atom_of store ~decl l with
          | None -> None
          (* The literal kept is the store's record of it ([shared_lit]), equal to the one
             handed over. [pb_lit a] is equal to it ([atom_of] reads [k] and the polarity
             off it and nothing else), so the explanations built from either are the
             same. *)
          | Some a -> go (c :: cs) (a :: atoms) (shared_lit store a l :: lits) rest)
  in
  go [] [] [] raw

(* The degree-1 entry, for [Clause]: atoms already resolved, every coefficient 1. Not a
   second constructor -- it is [finish] with D-0044's degenerate numbers, written out so
   that the one place the clause case is spelled is here. *)
let of_atoms ?names (atoms : atom list) : t =
  let lit (a : atom) =
    match names with
    | Some names when a.k = 1 && String.equal names.(Var.to_int a.x) a.name ->
        interned_lit names a.x a.positive
    | _ -> pb_lit a
  in
  finish (List.map (fun _ -> 1) atoms) atoms (List.map lit atoms) 1

(* The DISTINCT variables, in first-occurrence order (D-0226: a row lifted onto a ladder
   names one variable once per rung, and [Propagator.inst_vars] is kept for the life of
   the instance; every reader of it treats it as a set). *)
let vars t =
  let n = t.n_terms in
  if n <= 1 then Array.to_list t.xv
  else
    let seen = Hashtbl.create n in
    let acc = ref [] in
    for i = n - 1 downto 0 do
      Hashtbl.replace seen (Var.to_int t.xv.(i)) i
    done;
    for i = n - 1 downto 0 do
      if Hashtbl.find seen (Var.to_int t.xv.(i)) = i then acc := t.xv.(i) :: !acc
    done;
    !acc

let literals t = Array.to_list t.lits
let width t = t.n_terms
let degree t = t.degree
let coeffs t = Array.to_list t.coef

(* The row as (coefficient, literal) pairs in term order, as [Propagator.pb_row] and
   [Learned.raw_terms] give it: the row this instance propagates, at its own degree. *)
let raw_terms t = List.init t.n_terms (fun i -> (t.coef.(i), t.lits.(i)))

(* ------------------------------------------------------------------- bound facts *)

(* The facts lib/core/trace.ml negates into the tail of a trace line, the other projection
   of D-0018's rule that a branch nogood is RUP over the branch's own trace. A literal
   that is FALSE is a bound fact -- `x <= k - 1` for a positive occurrence, `x >= k` for a
   negative one -- which is exactly [Lit.negate] of the literal, so the line [Trace]
   builds, [claim :: List.map Lit.negate facts], comes out as the clause [reason_clause]
   built.

   M2-T8 / D-0026: the declared bound is IN the fact, so whether it materialises to a
   literal at all is [Reason.lit_of_fact]'s test and not this module's. *)
let falsity_fact a =
  if a.positive then Reason.at_most ~name:a.name ~decl:a.decl_hi (a.k - 1)
  else Reason.at_least ~name:a.name ~decl:a.decl_lo a.k

(* [falsity_fact (atom_at t i)], without the atom. *)
let falsity_fact_at t i =
  if positive_at t i then Reason.at_most ~name:(name_at t i) ~decl:t.dhi.(i) (t.kv.(i) - 1)
  else Reason.at_least ~name:(name_at t i) ~decl:t.dlo.(i) t.kv.(i)

(* ------------------------------------------------------------------- propagation *)

(* LIVE domains, every call. See the header: this is the whole difference between this
   object and [Propagator.pb_row].

   M11-complexity-T14: the bounds are read off the domain record once ([d.Domain.lo],
   [d.Domain.hi]) rather than through [Domain.lo]/[Domain.hi]. The values are the same;
   the difference is that dune's default (dev) profile compiles with [-opaque], so a
   cross-module accessor is never inlined and each was a call, two or three per literal on
   the hottest loop of a clause-heavy model ([status] and [falsified] were 12 % of a QR48
   node with their callees). *)
let status store a =
  let d = Store.get store a.x in
  if a.positive then
    if d.Domain.lo >= a.k then Sat_lit else if d.Domain.hi < a.k then Unsat_lit else Open
  else if d.Domain.hi < a.k then Sat_lit
  else if d.Domain.lo >= a.k then Unsat_lit
  else Open

(* [status store a = Unsat_lit], in one test: `x >= k` is false iff [hi x < k],
   `x <= k - 1` iff [lo x >= k]. The [Sat_lit] arm [status] tries first cannot hold at the
   same time, since [lo <= hi] (I-D1). The walks of [quiet] and the learned clause's
   watches ask only this. *)
let falsified store a =
  let d = Store.get store a.x in
  if a.positive then d.Domain.hi < a.k else d.Domain.lo >= a.k

(* [status store a = Sat_lit], in one test: `x >= k` holds iff [lo x >= k], `x <= k - 1`
   iff [hi x < k]. The satisfied-watch rule of [Clause.Learned_clause] asks only this
   (M11-complexity-T17, D-0173). *)
let holds store a =
  let d = Store.get store a.x in
  if a.positive then d.Domain.lo >= a.k else d.Domain.hi < a.k

(* The three above on term [i] of [t], reading its arrays (D-0226). Same tests. *)
let[@inline] status_at store t i =
  let d = Store.get store (Array.unsafe_get t.xv i) and k = Array.unsafe_get t.kv i in
  if positive_at t i then
    if d.Domain.lo >= k then Sat_lit else if d.Domain.hi < k then Unsat_lit else Open
  else if d.Domain.hi < k then Sat_lit
  else if d.Domain.lo >= k then Unsat_lit
  else Open

let[@inline] falsified_at store t i =
  let d = Store.get store (Array.unsafe_get t.xv i) in
  if positive_at t i then d.Domain.hi < Array.unsafe_get t.kv i
  else d.Domain.lo >= Array.unsafe_get t.kv i

let holds_at store t i =
  let d = Store.get store (Array.unsafe_get t.xv i) in
  if positive_at t i then d.Domain.lo >= Array.unsafe_get t.kv i
  else d.Domain.hi < Array.unsafe_get t.kv i

let is_false = function Unsat_lit -> true | Sat_lit | Open -> false
let is_open = function Open -> true | Sat_lit | Unsat_lit -> false

(* The explanation of one step, and the reason facts that go with it, read off the
   pass's snapshot [scratch.st].

   The step names every FALSIFIED term and, for a forcing, the forced term [claim] (a
   conflict passes [-1]). Both are taken IN TERM ORDER, which is what makes the degree-1
   case byte-identical to the clause propagator this replaced -- there the selected set
   is always the whole constraint, in the same order [pb] has, so the value handed to
   [Explanation.clause] is the same list.

   When the set IS the whole constraint the shared [expl_all] is returned instead of an
   equal fresh one, so lib/core/justify.ml's memoisation on physical identity still
   fires. That is not an optimisation of this module's making: it is the property
   clause.ml's header claims for a clause, preserved. *)
let reason_clause t ~claim =
  let picked = ref [] and facts = ref [] and n_picked = ref 0 in
  for j = t.n_terms - 1 downto 0 do
    let falsified = is_false scratch.st.(j) in
    if falsified || j = claim then (
      incr n_picked;
      picked := t.lits.(j) :: !picked;
      (* The FALSIFIED members are the facts. The forced literal is not a fact --
         [assign] passes it as [concludes] instead (D-0043: the conclusion is a
         [Reason.fact] carried on the justification), which is what lets [Store.apply]
         check the claim against the bound. *)
      if falsified then facts := falsity_fact_at t j :: !facts)
  done;
  let expl = if !n_picked = t.n_terms then expl_all t else Explanation.clause !picked in
  (expl, !facts)

(* Force term [i], which is open, true. A positive atom moves [lo] to [k], a negative one
   moves [hi] to [k - 1]; either way exactly ONE bound moves, so lib/core/trace.ml writes
   exactly one line for it. The reason is not optional and there is no factless mutator to
   reach for (I-P4: every change carries its explanation and its facts): without it the
   line would claim the new bound unconditionally, which is false.

   D-0043: [concludes] is the [Reason.fact] mirror of the bound handed to the mutator on
   the next line, against the same declared bounds [falsity_fact] uses, so [Store.apply]
   can check the two against each other. *)
let assign t store i =
  let expl, facts = reason_clause t ~claim:i in
  let x = t.xv.(i) and k = t.kv.(i) and positive = positive_at t i in
  let concludes =
    Some
      (if positive then Reason.at_least ~name:(name_at t i) ~decl:t.dlo.(i) k
       else Reason.at_most ~name:(name_at t i) ~decl:t.dhi.(i) (k - 1))
  in
  let j = Reason.because ~concludes facts expl in
  if positive then Store.set_lo store x k j else Store.set_hi store x (k - 1) j

let conflict_of t store =
  let expl, facts = reason_clause t ~claim:(-1) in
  Propagator.Conflict (Store.conflict store (Reason.because ~concludes:None facts expl))

(* ------------------------------------------------- the LADDER-EFFECTIVE coefficient

   The plain slack rule forces [l_i] when [a_i > slack], because falsifying [l_i] alone
   costs the left-hand side [a_i]. Over ORDER LITERALS that is an underestimate, and
   badly so, because the rungs of one variable are not independent: `[x >= 5]` entails
   `[x >= 3]`, so falsifying `[x >= 3]` falsifies `[x >= 5]` with it. The cost of
   falsifying a rung is therefore the whole suffix of that variable's rungs above it,
   not its own coefficient.

   MEASURED, and it is the difference between a propagator and an ornament. The plain
   rule prunes NOTHING on test/models/width_sat_depth.fzn, whose 24 learned rows have
   the shape `+2 a_ge_1 ... +2 a_ge_99 >= 98`: total coefficient 198, degree 98, slack
   100, and no single coefficient of 2 beats 100. Read with the ladder the same row says
   `a >= 49`, which is what it means. The Boolean models do not notice, because a
   `var bool` ladder has ONE rung (D-0007) and the two rules coincide -- which is why
   this is not visible at all on the php family.

   So:

     effective([x >= k])   =  sum of a_j over x's NON-FALSIFIED POSITIVE rungs with
                              threshold >= k
     effective(~[x >= k])  =  sum of a_j over x's NON-FALSIFIED NEGATIVE terms with
                              threshold <= k

   and a literal is forced when its EFFECTIVE coefficient exceeds the slack. Already
   falsified terms are excluded because the slack has already paid for them.

   The proof obligation is still discharged in one [rup], and the extra step is the
   checker's own unit propagation over rows that are already on the page. Negating the
   emitted clause sets `~[x >= k]`; the LADDER rows of the .opb (D-0028,
   docs/PROOF-FORMAT.md section 3) unit-propagate `~[x >= j]` for every j >= k; the row
   is then short by [effective] and violated, because [effective > slack]. Same argument
   mirrored for a negative claim. Nothing new is emitted and nothing new is cited -- the
   ladder rows are model rows, on the page before the first decision and retired by
   nothing, which is the same standing lib/core/ladder.ml's lift relies on.

   This is where the pre-M2-L13 clause propagator was already slightly weak and nobody
   had noticed: `[x >= 3] \/ [x >= 5]` with both literals open is the clause `[x >= 3]`,
   and the old [Two_open] arm declined to say so. It does not arise in practice --
   [Learn.minimise]'s [slot] keys on (variable, polarity) and subsumes same-direction
   pairs before a clause is built, and a `bool_clause` has one rung per variable -- and
   the suite's proofs are byte-identical across this change, which is what says so. *)
let effective t i =
  let xi = Var.to_int t.xv.(i) and pi = positive_at t i and ki = t.kv.(i) in
  let acc = ref 0 in
  for j = 0 to t.n_terms - 1 do
    if
      (not (is_false scratch.st.(j)))
      && Var.to_int t.xv.(j) = xi
      && positive_at t j = pi
      && if pi then t.kv.(j) >= ki else t.kv.(j) <= ki
    then acc := Checked.add !acc t.coef.(j)
  done;
  !acc

(* [effective] for every term of one pass, in O(row) (M11-complexity-T3, D-0142, E3 (a);
   before it, a hash table per pass grouped the terms and a group was walked per term,
   still quadratic in a group and allocating every pass, M6-T11 / D-0085).

   The terms [effective] adds for a term are the non-falsified ones of its group whose
   threshold is at least as strong as its own. The layout lists each group strongest
   first, so one walk that sums the non-falsified coefficients gives every term its value
   as the running sum at the end of its TIE RUN (the terms of the group with the same
   threshold, which count one another).

   Same number: the addends are [effective]'s and all of them are positive (the
   constructors keep only coefficients >= 1), so their order does not change the sum. The
   one thing an order can change is WHERE [Checked.add] overflows, and so the message it
   raises. That is kept exact rather than argued away: a running sum that would pass
   [max_int] is not taken, every term from there on in the group is marked [-1], and
   [mark_forceable] calls [effective] itself for such a term, which raises what it always
   raised, at the same query. Every other term gets its true sum, because the running sum
   only grows.

   The same walk resets each group's [gbest] for [mark_forceable]. *)
let effective_all t w =
  match w.groups with
  | None ->
      (* Every term its own group: [effective] adds the term's own coefficient while the
         term is non-false, and from 0 a single positive addend cannot overflow. *)
      for i = 0 to t.n_terms - 1 do
        scratch.gbest.(i) <- (if positive_at t i then min_int else max_int);
        scratch.eff.(i) <-
          (if is_false scratch.st.(i) then 0 else Array.unsafe_get t.coef i)
      done
  | Some g ->
      for gi = 0 to Array.length g.gfirst - 2 do
        let stop = g.gfirst.(gi + 1) in
        scratch.gbest.(gi) <-
          (if positive_at t g.dom.(g.gfirst.(gi)) then min_int else max_int);
        let sum = ref 0 and fits = ref true and p = ref g.gfirst.(gi) in
        while !p < stop do
          let k = Array.unsafe_get t.kv g.dom.(!p) in
          let q = ref !p in
          while !q < stop && Array.unsafe_get t.kv g.dom.(!q) = k do
            let j = g.dom.(!q) in
            (if not (is_false scratch.st.(j)) then
               let c = Array.unsafe_get t.coef j in
               if !sum > max_int - c then fits := false else sum := !sum + c);
            incr q
          done;
          let e = if !fits then !sum else -1 in
          for r = !p to !q - 1 do
            scratch.eff.(g.dom.(r)) <- e
          done;
          p := !q
        done
      done

(* The FORCEABLE terms are the open ones whose effective coefficient exceeds the slack.
   Of the forceable literals of one variable at one polarity only the STRONGEST claim is
   forced: the largest threshold among the positive ones, the smallest among the negative.
   The others are implied by it through the domain, so forcing them too would move no
   bound and would only risk a second trace line for one inference.

   [mark_forceable] records each group's strongest forceable threshold in [gbest] and
   says whether anything is forceable. It queries the terms in term order, as the list
   filter it replaced did, which is what keeps the [Checked] overflow of [effective_all]
   at the same query. [forced] is then "forceable and as strong as its group's best",
   which is "no forceable term of its group is strictly stronger", the old [strongest]. *)
let mark_forceable t w ~slack =
  let any = ref false in
  for i = 0 to t.n_terms - 1 do
    if is_open scratch.st.(i) then (
      if scratch.eff.(i) < 0 then scratch.eff.(i) <- effective t i;
      if scratch.eff.(i) > slack then (
        any := true;
        let k = Array.unsafe_get t.kv i and g = group w i in
        if positive_at t i then (if k > scratch.gbest.(g) then scratch.gbest.(g) <- k)
        else if k < scratch.gbest.(g) then scratch.gbest.(g) <- k))
  done;
  !any

let forced t w ~slack i =
  is_open scratch.st.(i)
  && scratch.eff.(i) > slack
  && Array.unsafe_get t.kv i = scratch.gbest.(group w i)

(* One pass, then repeat while the store moved.

   The loop is what a general PB row needs and a clause does not: forcing one literal
   can falsify a different literal on the SAME variable (`x >= 5` forced true falsifies
   `~[x >= 3]`), which shrinks the slack and can make a further term forceable. Each
   pass recomputes from live domains, so the fixpoint is reached without any cached
   counter -- see the header on why there is none.

   Termination: a pass only repeats when a [Store] mutator reported [Changed], and a
   change strictly narrows a domain over a finite box.

   Fixpoint (I-P2): on return there is nothing more to say about this constraint,
   because the last pass found no forceable term and a non-negative slack. *)

(* The pass, when it can be seen in advance to do nothing (M6-T22, D-0138). At degree 1
   with two non-false literals on DIFFERENT variables, the slack S - 1 (S the non-false
   coefficients' sum) is at least 1, so there is no conflict; and a literal is forced
   only when its LADDER-EFFECTIVE coefficient ([effective]) exceeds S - 1, i.e. reaches
   S, which needs ALL of the non-false coefficient sum to sit in that literal's own
   (variable, polarity) -- and a non-false literal on another variable, with its
   coefficient of at least 1, rules that out. So the pass would return [Fixpoint] having
   changed nothing, and [quiet] says so with one walk that stops at the second free
   variable, instead of the pass's walks over the whole row.

   Degree 1 is every clause ([Clause], learned or not) and only the clauses' rows here.
   On QR48 (D-0138) a learned clause runs 369 times per node and changes something 0.01
   times per node, and a `bool_clause` 270 times for 36: the runs this answers are the
   runs that change nothing, so every run that does change something happens in the same
   order on the same domains, and the trail and the proof are the same.

   M11-complexity-T3 (D-0142, E2 (a)): the walk is over the row's arrays with top-level
   functions, so it builds no closure per call, and it records the first two non-false
   literals in [t.scan], which is what lets a learned clause move its watches without a
   walk of its own. The predicate is the one above, split at the second non-false literal:
   "a non-false literal after the first one, on another variable" is "the second one is
   on another variable, or a non-false literal after the second one is". *)
let next_free store t i =
  (* [falsified_at] written out over the row's arrays read once (D-0375): the same test
     on the same terms in the same order, without reloading [t]'s fields at each term. *)
  let n = t.n_terms and xv = t.xv and kv = t.kv and pv = t.pv in
  let j = ref i in
  while
    !j < n
    &&
    let d = Store.get store (Array.unsafe_get xv !j) and k = Array.unsafe_get kv !j in
    if Bytes.unsafe_get pv !j <> '\000' then d.Domain.hi < k else d.Domain.lo >= k
  do
    incr j
  done;
  !j

let rec free_off store t xi i =
  let j = next_free store t i in
  j < t.n_terms
  && (Var.to_int (Array.unsafe_get t.xv j) <> xi || free_off store t xi (j + 1))

let quiet store t =
  t.degree = 1
  &&
  let n = t.n_terms in
  let f1 = next_free store t 0 in
  f1 < n
  &&
  let f2 = next_free store t (f1 + 1) in
  t.scan.f1 <- f1;
  t.scan.f2 <- f2;
  f2 < n
  &&
  let xi = Var.to_int (Array.unsafe_get t.xv f1) in
  Var.to_int (Array.unsafe_get t.xv f2) <> xi || free_off store t xi (f2 + 1)

(* The top of a pass: the snapshot F into [scratch.st], the number of open terms into
   [scratch.n_open], each group's open sum into [scratch.osum] and their largest into
   [scratch.max_open], and the slack, summed in term order from [-degree] through
   [Checked.add], or through [+] when the layout's [plain] says no partial sum can
   overflow. Reads the store, writes only [scratch].

   [max_open] (M20-pernode-T4, D-0208) is the largest ladder-effective coefficient of an
   open term, exactly. A term i of group g counts the non-false terms of g at least as
   strong as itself; a satisfied term of g is strictly weaker than any open one (for
   `x >= k`, satisfied is [k <= lo] and open is [lo < k <= hi]; mirrored for
   `x <= k - 1`), so what i counts is open terms of g only, and the weakest open term of g
   counts all of them. So [mark_forceable] finds a forceable term iff [slack < max_open],
   and [pass] returns at once when [slack >= max_open], which is most runs of a learned
   row (D-0208 section 6). [max_int] means "do not exit early", never "nothing is
   forceable". *)
let snapshot store t w =
  let n = t.n_terms in
  ensure_scratch n;
  let slack = ref (-t.degree) and n_open = ref 0 and mx = ref 0 and fits = ref true in
  let osum = scratch.osum and plain = w.plain and coef = t.coef in
  (match w.groups with
  | None ->
      for i = 0 to n - 1 do
        let c = Array.unsafe_get coef i in
        let s = status_at store t i in
        scratch.st.(i) <- s;
        match s with
        | Unsat_lit -> ()
        | Open ->
            incr n_open;
            if c > !mx then mx := c;
            slack := if plain then !slack + c else Checked.add !slack c
        | Sat_lit -> slack := if plain then !slack + c else Checked.add !slack c
      done
  | Some g ->
      Array.fill osum 0 (Array.length g.gfirst - 1) 0;
      for i = 0 to n - 1 do
        let c = Array.unsafe_get coef i in
        let s = status_at store t i in
        scratch.st.(i) <- s;
        match s with
        | Unsat_lit -> ()
        | Open ->
            incr n_open;
            let gi = g.gid.(i) in
            let o = osum.(gi) in
            if o > max_int - c then fits := false
            else (
              osum.(gi) <- o + c;
              if o + c > !mx then mx := o + c);
            slack := if plain then !slack + c else Checked.add !slack c
        | Sat_lit -> slack := if plain then !slack + c else Checked.add !slack c
      done);
  scratch.n_open <- !n_open;
  scratch.max_open <- (if !fits then !mx else max_int);
  !slack

(* THE GROUPED QUIET CHECK (D-0328). Does [pass] have nothing to do? It returns
   [Fixpoint] without a pruning exactly when the slack is >= 0 and >= the largest open
   sum of a group ([snapshot]'s [max_open]). Both numbers are read here group by group,
   with ONE [Store.get] per group and two binary searches in its thresholds: in a
   positive group (thresholds descending along [dom]) the falsified terms are the run
   [k > hi], the open ones [lo < k <= hi] and the satisfied ones [k <= lo]; in a negative
   group (ascending) the falsified run is [k <= lo], the open one [lo < k <= hi], the
   satisfied one [k > hi]. So the cost is the number of groups times a logarithm, where
   [snapshot] reads every term. A learned row resolved from linear rows is a few long
   ladder runs, read at every wake (D-0328's profiles: 45 to 70 % of the run in
   [snapshot] under BAGUETTE_PB_ONLY). Only when the layout has groups and is [plain];
   when it answers [true] it leaves in [scratch] the two numbers a [pass] would have
   (BAGUETTE_PB_WAKE=slack reads them), and nothing else a [pass] writes is read before
   the next [pass] rewrites it. Same answers, so the same search and the same proof. *)
let grouped_quiet store t w =
  match w.groups with
  | Some g when w.plain ->
      let gk = g.gk and gcum = g.gcum in
      (* The first position in [a, b) whose threshold is [<= v], thresholds descending;
         and the first whose threshold is [> v], thresholds ascending. Two loops written
         out rather than one taking a predicate: the closure call was a quarter of the
         run on tpp (D-0328). *)
      let first_le_desc a b v =
        let lo = ref a and hi = ref b in
        while !lo < !hi do
          let m = (!lo + !hi) lsr 1 in
          if Array.unsafe_get gk m <= v then hi := m else lo := m + 1
        done;
        !lo
      in
      let first_gt_asc a b v =
        let lo = ref a and hi = ref b in
        while !lo < !hi do
          let m = (!lo + !hi) lsr 1 in
          if Array.unsafe_get gk m > v then hi := m else lo := m + 1
        done;
        !lo
      in
      let ng = Array.length g.gvar in
      let slack = ref (-t.degree) and mx = ref 0 in
      for gi = 0 to ng - 1 do
        let a = Array.unsafe_get g.gfirst gi and b = Array.unsafe_get g.gfirst (gi + 1) in
        let d = Store.get store (Array.unsafe_get g.gvar gi) in
        let lo = d.Domain.lo and hi = d.Domain.hi in
        let f1, f2 =
          if Array.unsafe_get g.gpos gi then (first_le_desc a b hi, first_le_desc a b lo)
          else (first_gt_asc a b lo, first_gt_asc a b hi)
        in
        (* [f1, b) is not falsified, [f1, f2) is open *)
        slack := !slack + (Array.unsafe_get gcum b - Array.unsafe_get gcum f1);
        let o = Array.unsafe_get gcum f2 - Array.unsafe_get gcum f1 in
        if o > !mx then mx := o
      done;
      if !slack >= 0 && !slack >= !mx then (
        scratch.last_slack <- !slack;
        scratch.max_open <- !mx;
        true)
      else false
  | Some _ | None -> false

(* THE EARLY-EXIT QUIET CHECK (D-0328), the watched-literal idea for a PB row: [pass]
   does nothing as soon as the slack is >= [max_open], and [max_open <= cbound], so
   non-false terms summing to [degree + cbound] already prove it, whatever the other
   terms are. The terms are read from where the last such proof found its first non-false
   term ([t.scan.f1], which only a degree-1 row's [quiet] uses otherwise), round the row,
   until the sum is reached (quiet) or every term was read (not quiet: [pass] reads them
   again). On a row far from propagating, which is most wakes of a learned row, a handful
   of reads. Under the default wake only: BAGUETTE_PB_WAKE=slack reads a [pass]'s slack in
   [scratch], which this check does not compute. Same answers as [pass], so the same
   search and proof. Only on a row WITHOUT groups: a row with long ladder runs reads its
   falsified runs before reaching the sum, and [grouped_quiet] answers it in a logarithm
   per group (tpp_7_3_20_1: 41 s with the grouped check alone, 71 s with this one first). *)
let quick_enabled =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_WAKE" with
    | None | Some ("" | "all" | "watch" | "keyed") -> true
    | _ -> false)

let quick_quiet store t w =
  !quick_enabled && w.plain && w.cbound < max_int && w.groups = None
  && t.degree <= max_int - w.cbound
  &&
  let target = t.degree + w.cbound and n = t.n_terms in
  let s0 = t.scan.f1 in
  let s0 = if s0 >= 0 && s0 < n then s0 else 0 in
  let sum = ref 0 and i = ref s0 and cnt = ref 0 and first = ref (-1) in
  while !sum < target && !cnt < n do
    let j = !i in
    if not (falsified_at store t j) then (
      if !first < 0 then first := j;
      sum := !sum + Array.unsafe_get t.coef j);
    incr cnt;
    i := if j + 1 = n then 0 else j + 1
  done;
  if !sum >= target then (
    t.scan.f1 <- !first;
    (* The slack is not known here, only bounded: BAGUETTE_PB_WAKE=slack's [settle] must
       not read the last [pass]'s, so [max_open] says "unknown" (D-0300's I-P7 test). *)
    scratch.max_open <- max_int;
    true)
  else false

let rec propagate t store =
  if quiet store t then Propagator.Fixpoint
  else if t.degree > 1 && quick_quiet store t (layout t) then (
    Debug.check "D-0328: the early-exit quiet check agrees with the full snapshot"
      (fun () ->
        let w = layout t in
        let slack = snapshot store t w in
        let ok =
          slack >= 0
          && (scratch.n_open = 0
             || (slack >= scratch.max_open && scratch.max_open < max_int))
        in
        (* The check's snapshot wrote [max_open]; the check leaves it "unknown" as the
           quick check does, or BAGUETTE_PB_WAKE=slack's [settle] would pair it with a
           stale [last_slack] under BAGUETTE_DEBUG only (test_pb.ml's D-0300 check). *)
        scratch.max_open <- max_int;
        ok);
    Propagator.Fixpoint)
  else if t.degree > 1 && grouped_quiet store t (layout t) then (
    Debug.check "D-0328: the grouped quiet check agrees with the full snapshot" (fun () ->
        let w = layout t in
        let slack = snapshot store t w in
        slack >= 0
        && (scratch.n_open = 0
           || (slack >= scratch.max_open && scratch.max_open < max_int)));
    Propagator.Fixpoint)
  else pass t store

(* The pass over the layout (M11-complexity-T3, D-0142): the snapshot F and the slack in
   one walk, then -- only when a term is open -- [effective_all], [mark_forceable], and
   the forcings in term order. It allocates nothing unless it prunes or conflicts, and
   then only the explanation. Every step reads the snapshot, never the store, from the
   first walk on, so computing [forced] term by term while assigning gives the list the
   old pass computed whole before its first assignment. *)
and pass t store =
  let w = layout t in
  let n = t.n_terms in
  let slack = snapshot store t w in
  scratch.last_slack <- slack;
  if slack < 0 then conflict_of t store
  else if scratch.n_open = 0 || (slack >= scratch.max_open && scratch.max_open < max_int)
  then Propagator.Fixpoint
  else (
    effective_all t w;
    if not (mark_forceable t w ~slack) then Propagator.Fixpoint
    else
      let rec apply moved i =
        if i = n then if moved then propagate t store else Propagator.Fixpoint
        else if not (forced t w ~slack i) then apply moved (i + 1)
        else
          match assign t store i with
          | Store.Changed -> apply true (i + 1)
          | Store.Unchanged -> apply moved (i + 1)
          | Store.Conflict e ->
              (* Reachable, unlike the clause case: two forced literals on one
                 variable can be jointly unsatisfiable, and then the row plus the
                 snapshot F really is a contradiction. Forwarded exactly as
                 [Store.apply] returns it, the way every other propagator does. *)
              Propagator.Conflict e
      in
      apply false 0)

(* --------------------------------------------------------------------------------
   The learned face: a PB row this search derived, registered mid-search by
   lib/core/search.ml. Named apart from [name] above so that a trace, a fallback reason
   or an attribution failure says WHICH row -- a model row's or one this search derived
   -- which is the distinction lib/core/retention.ml's citation guard is about.

   A learned instance is on the page only while [Retention] holds it, so a [rup] citing
   it is RUP only while that constraint is live: whoever registers one must
   [Retention.cite] its id. [Search.register_learned_pb] does. That is the same coupling
   M2-L12 created for the learned clause. It matters because learned rows are evicted:
   the default retention policy is [tiered] (D-0226), not the keep-everything policy
   D-0051 had chosen. *)
module Learned_pb = struct
  type nonrec t = t

  let name = "learned_pb"
  let consistency = consistency
  let vars = vars
  let propagate = propagate
end

(* --------------------------------------------------------------------------------
   WHEN a learned row is woken (M19-config-T16, D-0287; the index and [slack], D-0300).

   A learned row declares BOUNDS and no advisor, so the engine wakes it on every bound
   move of every variable it names, in either direction and past any threshold. A run can
   only change something when a literal of the row has become FALSE since the row's last
   run: the slack falls only then (a literal turning true leaves it as it was), and a run
   ends at its own fixpoint ([propagate] reruns itself while it moved something). D-0283
   measured 22.8 runs per node at the median and a domain changed on 0.1 % of them; on
   nfc the rows run 900 to 1 600 times a node.

   BAGUETTE_PB_WAKE selects an advisor (I-P7: it may decline a wake only if, every change
   since the last run having been declined, a run now would change nothing):
   - [all], the default: none, every wake as before, every byte as before.
   - [false]: [falsified_on], a change of [v] is wanted iff some literal of the row on [v]
     is false NOW. A literal false now was falsified by a change of [v] asked while it was
     false, so if every change since the last run was declined, the falsified set is the
     one the last run saw: same slack, nothing open the run did not already force. It
     cannot tell a literal falsified long ago from one falsified just now.
   - [new]: [since_new], wanted iff some literal of the row on [v] is false now AND the
     trail entry that made it false ([Store.hi_below], [Store.lo_at_least]) is at or
     after the start of the row's last run, while the trail still holds that start
     ([Store.history_live]; otherwise as [false]). Every literal falsified since the last
     run is then asked yes at the change that falsified it, which is the I-P7 argument
     above.
   - [slack] (D-0300): the counter of PB solvers. The row keeps the slack and the largest
     open effective coefficient its last run ended with, and the coefficients of what has
     been falsified since; a change is wanted iff that slack, so lowered, is below that
     coefficient. See "The slack counter" below.
   - [watch] and [keyed] (D-0333, D-0342): the group watch, "WATCHED PROPAGATION" below;
     [count] (D-0346): the counter kept by the asks themselves and undone with the trail,
     "COUNTING PROPAGATION" below.
   [new] and [slack] keep the FIXPOINT. None of the three keeps the ORDER in general: the
   engine queues an instance at the first wake it accepts, and an advisor can move that
   later; hence a switch, off by default. Under BAGUETTE_PB_WAKE_DIAG=1 every ask of a
   learned row is classified and the counts printed at exit (with or without the switch):
   asks, those with a literal of the row on [v] false, those with one falsified since the
   last run.

   ---------------------------------------------------------------------------
   The INDEX: an ask costs the terms of the variable that moved (D-0300)
   ---------------------------------------------------------------------------

   An ask is a wake (the engine asks the advisor once per trail entry per watcher), so
   it is as frequent as the runs [all] pays, and D-0287's [new] scanned the WHOLE row on
   every ask, twice: it removed two thirds of the runs and cost 8 to 12 % more per node.
   A row's terms never change after [finish], so the index is built once, at the first
   ask ([windex]), and kept with the advisor's record ([since]); [all] never builds one.

     [wvar]    the row's distinct variables, ascending
     [wslot]   [v]'s position in [wvar], by an open-addressing table (linear probing, at
               most half full, [j + 1] per variable, 0 empty): an ask finds [v] in O(1)
               expected (a binary search over [wvar] was 8 % of nfc's instructions)
     [wfirst]  variable [j]'s POSITIVE terms are [wterm.(wfirst.(2j)) ..
               wterm.(wfirst.(2j+1) - 1)], its NEGATIVE ones [wterm.(wfirst.(2j+1)) ..
               wterm.(wfirst.(2j+2) - 1)]
     [wterm]   term indices, each of those runs by threshold ASCENDING (ties by index)

   Invariant: every term index appears exactly once in [wterm], in the run of its own
   (variable, polarity), and each run is sorted; [wslot] finds every variable of [wvar]
   at its position. [wcum.(p)] is the sum of the coefficients of [wterm.(0 .. p - 1)].
   [wplain] is [plain_sums] of the row (no sum of its coefficients overflows). Checked by [check_windex] when it is
   built, under BAGUETTE_DEBUG.

   [new] then needs ONE literal per polarity. A positive `x >= k` is false iff [hi < k],
   and of the false ones the one with the SMALLEST [k] was falsified LAST (an upper bound
   that falls crosses the larger thresholds first, so [Store.hi_below] is non-increasing
   in [k]); a negative `x <= k - 1` is false iff [lo >= k], and the one with the LARGEST
   such [k] was falsified last. "Some false literal on [v] falsified since [upto]" is
   therefore "that one literal was", a binary search in each run and at most two history
   searches, where D-0287 scanned the row. Same answer on every ask, so the same run
   order and the same bytes as D-0287's [new]; under BAGUETTE_DEBUG each answer is
   compared with the scan ([falsified_since], [falsified_on]), which stays for that.

   ---------------------------------------------------------------------------
   The slack counter ([slack], D-0300)
   ---------------------------------------------------------------------------

   COUNTER propagation of PB solvers (Devriendt, "Watched Propagation of 0-1 Integer Linear
   Constraints", CP 2020, doi 10.1007/978-3-030-58475-7_10: the slack kept as literals are
   assigned, the constraint looked at when it falls below the largest open coefficient). A
   backtracking counter must be undone with the trail, which this module refuses (the
   header's "No state across calls"); here it is never undone, it is THROWN AWAY: every
   number below is relative to the trail as it stood when the last run ended, and is read
   only while [Store.history_live] says that trail is still there.

   At the end of a run that reached its fixpoint ([settle]) the row keeps:
     [last]       the history of that moment (after the run's own entries);
     [slack0]     the slack then, and [maxo0] the largest open ladder-effective
                  coefficient then ([snapshot]'s [max_open]). At degree > 1 the run's
                  last [pass] computed both ([scratch.last_slack], [scratch.max_open]);
                  a clause's run makes no pass ([quiet]), so for it they are read off
                  the index, two boundaries per run of it and differences of [wcum].
                  [slack0 = unknown] when the row's sums may overflow ([wplain] false);
     per variable its bounds then ([slo], [shi], and as the last asked ones [alo],
     [ahi]); the first position of its positive run above that [hi] ([bhi]) and of its
     negative run above that [lo] ([blo]), found at the first ask that needs them
     ([bhi] = -1 until then) or by the clause's walk; [cnt] = 0, [dec] = 0.
   Measured on D-0287's ten instances (D-0300 section 2): a [settle] that read the
   slack off the index for every row cost 10 to 22 % of a triangular node, more than
   the pass it follows, hence the pass's numbers where there is a pass.
   An ask on [v] (variable [j]) while [last] is live counts [dec_j], the coefficients of
   v's terms false now and not at [last] (positive: [hi < k <= hi then]; negative: [lo
   then < k <= lo]): one binary search per polarity between the fixed ends, and a
   difference of [wcum], the coefficients' prefix sums along [wterm]; nothing at all when
   v's bounds are the ones its last ask saw ([alo], [ahi]: the engine asks once per trail
   entry, and the entries of one walk on [v] all see its final bounds). Then [dec +=
   dec_j - cnt.(j)], [cnt.(j) <- dec_j], and the change is wanted iff [slack0 - dec <
   maxo0].

   Why declining keeps the fixpoint. While [last] is live the trail since it has only
   grown or been cut back to a point at or after it, so every domain now is inside its
   domain at [last]. (a) [dec] is at least the true fall of the slack: a bound of [v]
   that moved since [v]'s last ask moved by a push, and every push that moves a bound of a
   variable of the row is asked (I-P7's premise; the row's own pushes happen inside its
   run, before [last]), so [cnt.(j)] was counted on a domain no wider than the current
   one and is at least [dec_j] now; a backtrack can only lower the truth below the count,
   which makes the test answer yes more, never less. So the true slack is at least
   [slack0 - dec]. (b) A term open now was open at [last] (its domain was wider), so the
   largest open effective coefficient now is at most [maxo0]. With [slack0 - dec >=
   maxo0 >= 0], the slack now is non-negative and at least every open effective
   coefficient: [pass] would find no conflict and nothing forceable ([snapshot]'s
   [max_open] note: forceable iff [slack < max_open]). When [last] is not live, the
   answer is [false]'s; when [slack0] is unknown, it is [new]'s question asked of [last]
   (falsified since the run ended). Under BAGUETTE_DEBUG every declined ask is re-run by
   the engine's [check_declined] (I-P7 read literally), for every mode.

   What it costs, only under the switch: the index (two ints per term, about five per
   variable) and six ints per variable for the counter; a run of the row adds [settle]'s
   walk, O(terms), beside the pass's own.
   It declines more than [new]: a falsified literal whose coefficient the slack can
   absorb no longer runs the row. It is not exact in bytes either (a later run, as for
   [new]). *)
let falsified_on store t v =
  let x = Var.to_int v in
  let rec go i =
    i < t.n_terms
    && ((Var.to_int (Array.unsafe_get t.xv i) = x && falsified_at store t i) || go (i + 1))
  in
  go 0

(* The trail position that made term [i] false (it is false now). *)
let falsified_by store t i =
  let x = Var.to_int (Array.unsafe_get t.xv i) and k = Array.unsafe_get t.kv i in
  if positive_at t i then Store.hi_below store x k else Store.lo_at_least store x k

let falsified_since store t ~upto v =
  let x = Var.to_int v in
  let rec go i =
    i < t.n_terms
    && (Var.to_int (Array.unsafe_get t.xv i) = x
        && falsified_at store t i
        && falsified_by store t i >= upto
       || go (i + 1))
  in
  go 0

type wake =
  | Wake_all
  | Wake_false
  | Wake_new
  | Wake_slack
  | Wake_watch
  | Wake_keyed
  | Wake_count

(* A reference, with the values read from it ([quick_enabled], [since_wanted],
   [watch_wanted], [count_on], [keys_on], the engine's count hook), so that bin/main.ml can
   set the free search's default after its flags are read ([set_wake], D-0367). *)
let wake_mode =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_WAKE" with
    | None | Some ("" | "all") -> Wake_all
    | Some "false" -> Wake_false
    | Some "new" -> Wake_new
    | Some "slack" -> Wake_slack
    | Some "watch" -> Wake_watch
    | Some "keyed" -> Wake_keyed
    | Some "count" -> Wake_count
    | Some s ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_PB_WAKE=%S is not a setting. Use all, false, new, \
              slack, watch, keyed or count."
             s);
        exit 2)

let wake_diag =
  match Sys.getenv_opt "BAGUETTE_PB_WAKE_DIAG" with
  | Some ("1" | "on") -> true
  | _ -> false

let () =
  if wake_diag then
    at_exit (fun () ->
        Printf.eprintf
          "diag: learned_pb_wakes mode=%s asks=%d with_false=%d with_new=%d\n%!"
          (match !wake_mode with
          | Wake_all -> "all"
          | Wake_false -> "false"
          | Wake_new -> "new"
          | Wake_slack -> "slack"
          | Wake_watch -> "watch"
          | Wake_keyed -> "keyed"
          | Wake_count -> "count")
          Counters.c.pb_asks Counters.c.pb_asks_false Counters.c.pb_asks_new)

(* ------------------------------------------------------------------ the index *)

type windex = {
  wvar : int array;
  wfirst : int array;
  wterm : int array;
  wslot : int array;
  wcum : int array;
  wplain : bool;
}

let no_windex =
  {
    wvar = [||];
    wfirst = [| 0 |];
    wterm = [||];
    wslot = [| 0 |];
    wcum = [| 0 |];
    wplain = false;
  }

(* [wslot]'s hash of a variable: Fibonacci hashing onto its power-of-two length. *)
let[@inline] slot_of x m = ((x * 0x1E3779B97F4A7C15) lsr 20) land (m - 1)

(* The position of [x] in [wvar], or -1: [wslot] is an open-addressing table, linear
   probing, of [j + 1] for each variable [j] (0 is an empty slot), at most half full. *)
let find_var w x =
  let m = Array.length w.wslot in
  if m = 0 then (
    (* no hash table (a counting row, D-0348): [wvar] is ascending *)
    let lo = ref 0
    and hi = ref (Array.length w.wvar) in
    while !lo < !hi do
      let mid = (!lo + !hi) lsr 1 in
      if Array.unsafe_get w.wvar mid < x then lo := mid + 1 else hi := mid
    done;
    if !lo < Array.length w.wvar && Array.unsafe_get w.wvar !lo = x then !lo else -1)
  else
    let rec go p =
      let e = Array.unsafe_get w.wslot p in
      if e = 0 then -1
      else if Array.unsafe_get w.wvar (e - 1) = x then e - 1
      else go ((p + 1) land (m - 1))
    in
    go (slot_of x m)

let check_windex t w =
  let n = t.n_terms and nv = Array.length w.wvar in
  let seen = Array.make n false in
  Debug.check "D-0300: the index lists every term once, in its own sorted run" (fun () ->
      Array.length w.wterm = n
      && Array.length w.wfirst = (2 * nv) + 1
      && w.wfirst.(2 * nv) = n
      &&
      let ok = ref true in
      for j = 0 to nv - 1 do
        if j > 0 && w.wvar.(j - 1) >= w.wvar.(j) then ok := false;
        for pol = 0 to 1 do
          for p = w.wfirst.((2 * j) + pol) to w.wfirst.((2 * j) + pol + 1) - 1 do
            let i = w.wterm.(p) in
            if seen.(i) then ok := false;
            seen.(i) <- true;
            if Var.to_int t.xv.(i) <> w.wvar.(j) || positive_at t i <> (pol = 0) then
              ok := false;
            if p > w.wfirst.((2 * j) + pol) && t.kv.(w.wterm.(p - 1)) > t.kv.(i) then
              ok := false
          done
        done
      done;
      !ok && Array.for_all Fun.id seen
      &&
      let found = ref true in
      Array.iteri (fun j x -> if find_var w x <> j then found := false) w.wvar;
      !found)

let windex_of ?(slots = true) t =
  let n = t.n_terms in
  let key i = (2 * Var.to_int t.xv.(i)) + if positive_at t i then 0 else 1 in
  let ord = Array.init n Fun.id in
  Array.sort
    (fun a b ->
      let c = Int.compare (key a) (key b) in
      if c <> 0 then c
      else
        let c = Int.compare t.kv.(a) t.kv.(b) in
        if c <> 0 then c else Int.compare a b)
    ord;
  let nv = ref 0 in
  Array.iteri
    (fun p i ->
      if p = 0 || Var.to_int t.xv.(ord.(p - 1)) <> Var.to_int t.xv.(i) then incr nv)
    ord;
  let wvar = Array.make !nv 0 and wfirst = Array.make ((2 * !nv) + 1) n in
  (* Fill each variable's two run starts from the back, so that an empty run starts
     where the next one does. *)
  let j = ref !nv in
  for p = n - 1 downto 0 do
    let i = ord.(p) in
    let x = Var.to_int t.xv.(i) in
    if p = n - 1 || Var.to_int t.xv.(ord.(p + 1)) <> x then (
      decr j;
      wvar.(!j) <- x;
      wfirst.((2 * !j) + 1) <- wfirst.((2 * !j) + 2));
    if positive_at t i then wfirst.(2 * !j) <- p
    else (
      wfirst.((2 * !j) + 1) <- p;
      wfirst.(2 * !j) <- p)
  done;
  let wslot =
    if not slots then [||]
    else
      let m = ref 4 in
      while !m < 2 * !nv do
        m := 2 * !m
      done;
      let wslot = Array.make !m 0 in
      Array.iteri
        (fun j x ->
          let p = ref (slot_of x !m) in
          while wslot.(!p) <> 0 do
            p := (!p + 1) land (!m - 1)
          done;
          wslot.(!p) <- j + 1)
        wvar;
      wslot
  in
  let wcum = Array.make (n + 1) 0 in
  for p = 0 to n - 1 do
    wcum.(p + 1) <- wcum.(p) + t.coef.(ord.(p))
  done;
  let w =
    { wvar; wfirst; wterm = ord; wslot; wcum; wplain = plain_sums t.coef t.degree }
  in
  if Debug.enabled then check_windex t w;
  w

(* In a run [a, b) of [wterm] sorted by threshold ascending, the first position whose
   threshold is greater than [c] ([b] when none). *)
let first_above t w a b c =
  let lo = ref a and hi = ref b in
  while !lo < !hi do
    let mid = (!lo + !hi) lsr 1 in
    if Array.unsafe_get t.kv (Array.unsafe_get w.wterm mid) > c then hi := mid
    else lo := mid + 1
  done;
  !lo

(* ------------------------------------------------------------------ the record *)

(* A learned row with what its advisor keeps between two runs: [last], the history of the
   start of the last run ([new], [false] ignores it) or of its end ([slack]); the index,
   built at the first ask; and [slack]'s counter (the section above). *)
type since = {
  row : t;
  mutable last : Store.history option;
  mutable idx : windex;
  mutable slack0 : int;
  mutable maxo0 : int;
  mutable dec : int;
  mutable slo : int array;
  mutable shi : int array;
  mutable bhi : int array;
  mutable blo : int array;
  mutable alo : int array;
  mutable ahi : int array;
  mutable cnt : int array;
}

let unknown = min_int

let since_of row =
  {
    row;
    last = None;
    idx = no_windex;
    slack0 = unknown;
    maxo0 = 0;
    dec = 0;
    slo = [||];
    shi = [||];
    bhi = [||];
    blo = [||];
    alo = [||];
    ahi = [||];
    cnt = [||];
  }

let windex s =
  if s.idx != no_windex || s.row.n_terms = 0 then s.idx
  else
    let w = windex_of s.row in
    s.idx <- w;
    let nv = Array.length w.wvar in
    s.slo <- Array.make nv 0;
    s.shi <- Array.make nv 0;
    s.bhi <- Array.make nv 0;
    s.blo <- Array.make nv 0;
    s.alo <- Array.make nv 0;
    s.ahi <- Array.make nv 0;
    s.cnt <- Array.make nv 0;
    w

(* [slack]'s end of a run that reached its fixpoint (the section above, "The slack
   counter"): the history after it, every variable's bounds, the counts at zero, and the
   slack and the largest open effective coefficient NOW. At degree > 1 they are the last
   pass's. For a clause they are read off the index: a term of either polarity on [x]
   with threshold [k] is open iff [lo < k <= hi]; a positive one is true iff [k <= lo]
   and false iff [hi < k], a negative one true iff [hi < k] and false iff [k <= lo]. Each
   run being sorted, that is two boundaries per run and every sum a difference of [wcum].
   A (variable, polarity) run is a group of [layout], so its open sum is the group's
   [osum] and their largest is [snapshot]'s [max_open]. [unknown] when the row's sums may
   overflow ([wplain]) or the pass's [max_open] did. *)
let settle s store =
  let w = windex s in
  let t = s.row and c = w.wcum in
  s.last <- Some (Store.history store);
  s.dec <- 0;
  let nv = Array.length w.wvar in
  if t.degree > 1 then (
    (* [propagate] was [pass], whose last snapshot is this state: its slack and its
       [max_open] are the numbers, and only the bounds are left to record. *)
    for j = 0 to nv - 1 do
      let d = Store.get store (Array.unsafe_get w.wvar j) in
      let lo = d.Domain.lo and hi = d.Domain.hi in
      Array.unsafe_set s.slo j lo;
      Array.unsafe_set s.shi j hi;
      Array.unsafe_set s.alo j lo;
      Array.unsafe_set s.ahi j hi;
      Array.unsafe_set s.bhi j (-1);
      Array.unsafe_set s.cnt j 0
    done;
    if w.wplain && scratch.max_open < max_int then (
      s.slack0 <- scratch.last_slack;
      s.maxo0 <- scratch.max_open)
    else s.slack0 <- unknown)
  else
    let slack = ref (-t.degree) and mx = ref 0 in
    for j = 0 to nv - 1 do
      let d = Store.get store (Array.unsafe_get w.wvar j) in
      let lo = d.Domain.lo and hi = d.Domain.hi in
      let p0 = Array.unsafe_get w.wfirst (2 * j)
      and p1 = Array.unsafe_get w.wfirst ((2 * j) + 1)
      and p2 = Array.unsafe_get w.wfirst ((2 * j) + 2) in
      Array.unsafe_set s.slo j lo;
      Array.unsafe_set s.shi j hi;
      Array.unsafe_set s.alo j lo;
      Array.unsafe_set s.ahi j hi;
      Array.unsafe_set s.cnt j 0;
      (* Positive: true [p0, a), open [a, b), false [b, p1). Negative: false [p1, a'),
         open [a', b'), true [b', p2). *)
      let a = first_above t w p0 p1 lo in
      let b = first_above t w a p1 hi in
      let a' = first_above t w p1 p2 lo in
      let b' = first_above t w a' p2 hi in
      Array.unsafe_set s.bhi j b;
      Array.unsafe_set s.blo j a';
      let cu p = Array.unsafe_get c p in
      slack := !slack + (cu b - cu p0) + (cu p2 - cu a');
      let o = cu b - cu a and o' = cu b' - cu a' in
      if o > !mx then mx := o;
      if o' > !mx then mx := o'
    done;
    if w.wplain then (
      s.slack0 <- !slack;
      s.maxo0 <- !mx)
    else s.slack0 <- unknown

module Learned_pb_since = struct
  type t = since

  let name = Learned_pb.name
  let consistency = consistency
  let vars s = vars s.row

  let propagate s store =
    match !wake_mode with
    | Wake_slack -> (
        match propagate s.row store with
        | Propagator.Fixpoint as r ->
            settle s store;
            r
        | Propagator.Conflict _ as r ->
            s.last <- None;
            r)
    | Wake_all | Wake_false | Wake_new | Wake_watch | Wake_keyed | Wake_count ->
        s.last <- Some (Store.history store);
        propagate s.row store
end

(* ------------------------------------------------------------------ the asks *)

(* [falsified_on] through the index: is a literal on variable [j] false now? The smallest
   positive threshold is false first, the largest negative one. *)
let any_false t w j (d : Domain.t) =
  let p0 = w.wfirst.(2 * j)
  and p1 = w.wfirst.((2 * j) + 1)
  and p2 = w.wfirst.((2 * j) + 2) in
  (p1 > p0 && t.kv.(w.wterm.(p1 - 1)) > d.Domain.hi)
  || (p2 > p1 && t.kv.(w.wterm.(p1)) <= d.Domain.lo)

(* [falsified_since] through the index: the literal of each polarity falsified LAST (the
   section above), asked of the history. *)
let false_since store t w j x (d : Domain.t) ~upto =
  let p0 = w.wfirst.(2 * j)
  and p1 = w.wfirst.((2 * j) + 1)
  and p2 = w.wfirst.((2 * j) + 2) in
  (let q = first_above t w p0 p1 d.Domain.hi in
   q < p1 && Store.hi_below store x t.kv.(w.wterm.(q)) >= upto)
  ||
  let q = first_above t w p1 p2 d.Domain.lo in
  q > p1 && Store.lo_at_least store x t.kv.(w.wterm.(q - 1)) >= upto

let since_new store s v =
  let x = Var.to_int v in
  let r =
    let w = windex s in
    let j = find_var w x in
    j >= 0
    &&
    let d = Store.get store x in
    match s.last with
    | Some h when Store.history_live h ->
        false_since store s.row w j x d ~upto:(Store.history_upto h)
    | Some _ | None -> any_false s.row w j d
  in
  if Debug.enabled then
    Debug.check "D-0300: the indexed since-last-run ask is the scan's" (fun () ->
        r
        =
        match s.last with
        | Some h when Store.history_live h ->
            falsified_since store s.row ~upto:(Store.history_upto h) v
        | Some _ | None -> falsified_on store s.row v);
  r

(* [falsified_on] through the index. *)
let false_now store s v =
  let x = Var.to_int v in
  let w = windex s in
  let j = find_var w x in
  j >= 0 && any_false s.row w j (Store.get store x)

(* [slack]'s ask (the section above). *)
let since_slack store s v =
  let x = Var.to_int v in
  let w = windex s in
  let j = find_var w x in
  j >= 0
  &&
  let t = s.row and d = Store.get store x in
  match s.last with
  | Some h when Store.history_live h ->
      if s.slack0 = unknown then false_since store t w j x d ~upto:(Store.history_upto h)
      else
        let hi = d.Domain.hi and lo = d.Domain.lo in
        if lo <> Array.unsafe_get s.alo j || hi <> Array.unsafe_get s.ahi j then (
          (* v's bounds moved since its last ask: recount. Positive terms false now and
             not then are hi < k <= hi at [last], the positions [first_above hi, bhi);
             negative ones lo at [last] < k <= lo, [blo, first_above lo). Their
             coefficients are a difference of [wcum]. *)
          Array.unsafe_set s.alo j lo;
          Array.unsafe_set s.ahi j hi;
          let p0 = w.wfirst.(2 * j)
          and p1 = w.wfirst.((2 * j) + 1)
          and p2 = w.wfirst.((2 * j) + 2) in
          if Array.unsafe_get s.bhi j < 0 then (
            Array.unsafe_set s.bhi j (first_above t w p0 p1 (Array.unsafe_get s.shi j));
            Array.unsafe_set s.blo j (first_above t w p1 p2 (Array.unsafe_get s.slo j)));
          let bhi = Array.unsafe_get s.bhi j and blo = Array.unsafe_get s.blo j in
          let c = w.wcum in
          let dj =
            Array.unsafe_get c bhi
            - Array.unsafe_get c (first_above t w p0 bhi hi)
            + Array.unsafe_get c (first_above t w blo p2 lo)
            - Array.unsafe_get c blo
          in
          s.dec <- s.dec + dj - Array.unsafe_get s.cnt j;
          Array.unsafe_set s.cnt j dj);
        s.slack0 - s.dec < s.maxo0
  | Some _ | None -> any_false t w j d

(* The advisor of a row packed as [Learned_pb_since]. *)
let since_advisor s : Propagator.advisor =
  let ask store v =
    if wake_diag then (
      Counters.c.pb_asks <- Counters.c.pb_asks + 1;
      let f = false_now store s v in
      if f then Counters.c.pb_asks_false <- Counters.c.pb_asks_false + 1;
      let n = f && since_new store s v in
      if n then Counters.c.pb_asks_new <- Counters.c.pb_asks_new + 1;
      match !wake_mode with
      | Wake_all | Wake_watch | Wake_keyed | Wake_count -> true
      | Wake_false -> f
      | Wake_new -> n
      | Wake_slack -> since_slack store s v)
    else
      match !wake_mode with
      | Wake_all | Wake_watch | Wake_keyed | Wake_count -> true
      | Wake_false -> false_now store s v
      | Wake_new -> since_new store s v
      | Wake_slack -> since_slack store s v
  in
  { Propagator.ask; watched = None; watch_set = None }

(* Whether [Learned.pb_instance] packs [Learned_pb_since] with [since_advisor] (the switch
   or the diagnosis) or [Learned_pb] with the engine's default. *)
let since_wanted =
  ref
    (wake_diag
    || (!wake_mode <> Wake_all && !wake_mode <> Wake_watch && !wake_mode <> Wake_keyed))

(* ------------------------------------------------------------------------------------
   WATCHED PROPAGATION of a learned row, by GROUP (D-0328, D-0333), BAGUETTE_PB_WAKE=watch.

   A GROUP is one (variable, polarity) run of the row, as the index keeps it ([windex]:
   the terms `x >= k` of one variable, or its terms `x <= k - 1`, by threshold). A row
   without ladder groups is the case where every group has one term, so one rule serves
   every learned row. The row holds a REQUIREMENT on some groups, always the group's WEAK
   END: in a positive group the terms with [k <= kp], all non-false iff [hi >= kp]; in a
   negative one the terms with [k >= kn], all non-false iff [lo < kn]. Its AMOUNT is their
   coefficients' sum. The engine asks the row only on the slots of the groups with a
   requirement ([Propagator.inst_watch_set]: [watch_hi] for a positive group, whose terms
   only an upper-bound move falsifies, [watch_lo] for a negative one), and the advisor says
   yes to a change of [v] iff a requirement on [v] FAILS now ([hi < kp] or [lo >= kn]): one
   index lookup, one domain read, two comparisons.

   THE CONDITION. With W the groups with a requirement and r_g their amounts,

       sum_W r_g  -  max_W r_g  >=  degree.

   While every requirement holds the pass does nothing, whatever the other terms do. For
   any group g, the non-false terms of the OTHER groups sum to at least sum_W r - max_W r
   (when g is in W the others hold all of W but r_g <= max_W r; when it is not, all of W),
   so at least the degree, and the slack (the non-false sum minus the degree) is at least
   the non-false sum of g, which is at least every open effective coefficient of g
   ([effective] adds non-false terms of g only). So the slack is >= 0 and >= [max_open]:
   no conflict and nothing forceable ([snapshot]'s note on [max_open]). It replaces the
   first version's [degree + cbound] (D-0328), which counted the largest group of the ROW
   where only the largest WATCHED amount matters: on a row of long ladder runs [cbound]
   is a large part of the row, and the rows with groups could not be watched with it.

   THE CHOICE, after every run, kept while it still holds. (a) When the non-false terms can
   reach the condition: the requirements of the last choice that still hold are kept, then
   groups are added at their whole non-false amount, round the row from after the last
   group added, the last one only as far as the condition needs (the shortest weak end).
   Kept after a run while every requirement holds. (b) When they cannot: every group's
   whole non-false part, then FALSE terms, latest falsified first ([Store.hi_below] and
   [Store.lo_at_least] give the trail position that falsified a term), each extending its
   group's requirement outward from its cut, until the condition holds or every term is
   taken. With the integer terms ([batch_false], D-0337) a group's false terms are taken a
   falsifying ENTRY at a time, every threshold one bound move falsified at once: the
   order is still latest first, with ties at one position, which is what the argument
   below reads. A requirement that takes a false term fails now: every move of its slot is asked
   yes. Kept after a run while the trail still holds the choice's ([Store.history_live]:
   nothing was popped below it, so the false terms are the same, falsified by the same
   entries) and no watched non-false term was falsified since. When the row's sums may
   overflow ([wplain] false) every group is required whole, once: the advisor is then
   BAGUETTE_PB_WAKE=false's on the falsifying slots, (b) with every term taken.

   A RUN OF A ROW IN (a) first makes the choice again; when (a) is reached the pass is not
   made, since the condition says it would do nothing (RoundingSat's watched propagation
   looks for new watches before it propagates). Otherwise the pass, then (b): a pass only
   lowers the non-false amounts, so (a), out of reach before it, is out of reach after it.
   Measured on the three probes of D-0333 (instructions, one run each, the same search):
   QR48 -11 %, tpp_7_3_20_1 -3 %.

   THE KEPT REQUIREMENTS' AMOUNTS ARE STORED (D-0338). A run in (a) rereads each kept
   requirement's bound only, and its amount, the sum and the largest are stored ([ap], [an],
   [wsum], [wmx]), where each kept requirement cost a binary search: a kept requirement's
   threshold does not move, so its amount is the search's, and the choice, hence the search,
   is the same (on a run that repeats a threshold too, since D-0373: [pos_end]). Reading
   only the groups the advisor answered yes since the choice was tried
   and is NOT sound here: the engine runs a learned row born after the fixpoint its call
   seeds from without asking it ([Engine.seed_dirty]: a row learned before a backjump is
   re-seeded after the backjump), so a requirement can fail with no ask; BAGUETTE_DEBUG's
   [check_watch] caught it on test/models/gccvar_hole_opt. D-0333 had restricted such a
   reread to runs with nothing popped below the last check, which does not cover that case
   either (a pop that stays above the choice).

   WHY I-P7 HOLDS, backtracks included. Let R be the row's last run and F the fixpoint the
   engine's current call seeded from: a prefix of the current trail where the row was at
   its own fixpoint, every trail entry above it asked in this call, by the seed or by the
   walk ("THE INCREMENTAL SEED" in lib/core/engine.ml). A decline at a time T of the call
   claims a run at T would do nothing, when every ask of the call so far was declined.
   Within a call nothing is popped, so a failed requirement stays failed and is asked yes
   at the first entry on its slot. An entry at or below F that falsified a term after R
   (in time) was asked yes when it was pushed, and the row ran before F was recorded (a
   call that ends in a conflict records no fixpoint, and the next call's seed asks the
   entry again), so it contradicts R being the last run: every term false at T through
   an entry at or below F was false at R.
   (a) Every requirement was non-false at R. One that fails at T was falsified above F
   (asked yes: excluded) or at or below F (false at R: excluded). So all hold at T, and
   the condition, a property of the store at T alone, says a run does nothing.
   (b) Every term non-false at R is required. A term n false at T and not at F was
   falsified above F, by an asked entry, so n is not required (else that ask said yes): n
   was false at R, falsified on R's trail by an entry that is not in F's prefix. If there
   is no such n, the falsified set at T is F's (T's domains are inside F's), the open terms
   are F's or fewer and their effective coefficients and the slack are F's, and the row was
   at its fixpoint at F: a run does nothing. If there is one, every required false term was
   falsified at or after n on R's trail (latest first), so above F: if that entry is still
   on the trail it was asked yes; so it was popped, and a required term false at T was
   falsified again above F and asked yes. With the required non-false terms as in (a),
   every requirement holds at T, and the choice had stopped at the condition (taking every
   term would have required n): a run does nothing. A (b) choice kept after a later run R'
   is a choice made at R' (same falsified terms by the same entries, same non-false ones).
   Under BAGUETTE_DEBUG the choice checks its own postcondition ([check_watch]), the engine
   checks after every run that the advisor declines every variable off the slots
   ([Engine.sync_watch_set]) and runs every declined wake ([Engine.check_declined]).

   Same answers as the default wake, so the same deductions; the ORDER in which the engine
   runs instances differs (a row is no longer queued on every change), hence other trees
   and proofs. A switch.

   THE KEYS (D-0342), BAGUETTE_PB_WAKE=keyed. The same watch, its thresholds handed to the
   engine ([Propagator.inst_watch_keys]): the arrays [kp] and [kn] themselves, and with each
   slot the CELL of its variable in them ([wcell], the variable's index [j] in [wix]). The
   advisor's answer is [hi < kp.(j) || lo >= kn.(j)] ([watch_advisor]), so the engine reads
   those two cells in its loop instead of calling it, which saves the call, the index lookup
   and a domain read per ask (lib/core/engine.ml, "THE KEYED WATCH SET"). D-0342 section 2
   measured the asks at 9 % to 43 % of a run under [watch], most of them declined on nfc.
   The arrays are the row's own, read at ask time as the advisor reads them, so nothing is
   copied when a requirement changes: a key the engine kept would have to be written at
   every choice, an O(requirements) pass per run that cost triangular n14 10 % more
   instructions (D-0342 section 4). [kp] and [kn] are allocated once ([rewatch], the first
   run) and written only by the row's runs, and a cell never changes for a variable; the
   cells are built and replaced with [wslots]. Same answers, hence the same search and the
   same bytes as [watch]; test/unit/test_pb.ml checks the cells against the advisor on every
   ask of its random rows, and BAGUETTE_DEBUG checks them in the engine. *)
type wstate = {
  wrow : t;
  mutable wix : windex;  (** built at the first choice *)
  mutable kp : int array;
      (** per variable of [wix]: the positive requirement's strongest threshold, [min_int]
          for none *)
  mutable kn : int array;
      (** the negative requirement's weakest threshold, [max_int] for none *)
  (* D-0360: [wcase] and the counter's fields follow the keys, so that an ask of a counting
     row reads two lines of this record (the header, [wrow], [wix], [kp], [kn], [wcase],
     [cc], [ctb], then the base and the open bound) instead of four spread over it; since
     D-0363 the slack, its bound and the epoch are in the table [ctab], and the engine's
     unit ask reads none of this record. *)
  mutable wcase : int;
      (** 0 no choice yet (every ask yes), 1 (a), 2 (b), 3 every group whole (overflow) *)
  mutable cc : int array;
      (** COUNTING (D-0346, [wcase = 4]): EVERYTHING AN ASK READS, IN ONE ARRAY (D-0360,
          "THE LAYOUT"). For cell [j], the line [cc.(8 j .. 8 j + 7)]: [cc.(8 j)] the CUT of
          its positive run (its counted terms are the positions [p0 .. q - 1]),
          [cc.(8 j + 1)] their coefficients (the positive terms non-false when the cell was
          last counted), [cc.(8 j + 2)] the cut of its negative run (counted positions
          [r .. p2 - 1]), [cc.(8 j + 3)] theirs, then the run bounds [p0], [p1], [p2]
          ([wfirst.(2 j .. 2 j + 2)]) and the cell's variable. From [ctb] on, position [p]
          of [wterm]'s order as two ints: [cc.(ctb + 2 p)] its threshold
          ([kv.(wterm.(p))]) and [cc.(ctb + 2 p + 1)] [wcum.(p)] *)
  mutable ctb : int;  (** where [cc]'s positions start: 8 times the cells *)
  mutable cu : int array;
      (** COUNTING, THE UNIT CELLS (D-0363): per cell, the coefficient of its one term when it
          has exactly one ([+a] a positive term, [-a] a negative one), else 0. A unit cell's
          cut and count are not kept in [cc]: they are its key's (see "THE UNIT CELLS") *)
  mutable cord : int array;
      (** COUNTING (D-0366): the cells as pairs [cell, cap], [cap] the largest count the cell
          can have (the larger side's coefficients), in decreasing [cap]: the order
          [count_open_bound] visits them in, so that it stops at the first cell whose [cap]
          the bound so far reaches *)
  mutable cslot : int;
      (** COUNTING (D-0363): the row's slot in the dense table [ctab] ("THE UNIT ASK"),
          which holds its slack (the sum of the counts minus the degree), [cmx] (at least
          every count), its counting EPOCH (D-0360: a record of the one undo log is undone
          only while the row's epoch is the record's; a count from the store
          ([count_resync]) and a turn to a watch ([to_watch]) start a new one, which drops
          the older records as the per-row log's clearing did; since D-0363 an epoch is a
          number no other epoch of any row has had), whether an ask may be declined from the
          table, and the degree; [-1] before the row counts *)
  mutable cbase : int;  (** the trail length at the last [count_resync] *)
  mutable cstale : bool;
      (** a backtrack went below [cbase]: counts low, resync at next use *)
  mutable cgen : int;  (** the undo generation of the records ([ugen]) *)
  mutable cob : int;
      (** BAGUETTE_PB_COUNT_OPEN (D-0353): the OPEN BOUND, at least every side's counted
          coefficients that are not true, while [cob_len] says it holds *)
  mutable cob_len : int;
      (** the trail length when [cob] was taken, [-1] for none: [cob] holds while the trail
          still holds that prefix ([cob_wit] its last entry) *)
  mutable cob_wit : Store.entry;
  mutable cp : int array;
      (** (b) only: the threshold of the strongest non-false positive term at the choice
          ([min_int]: none); its cut is unchanged while [hi >= cp] *)
  mutable cn : int array;
      (** (b) only: the same for the negative run, unchanged while [lo < cn] *)
  mutable wvars : int array;  (** the variables of [wix] with a requirement, ascending *)
  mutable wslots : Propagator.watch array;  (** their slots, sorted and distinct *)
  mutable wcell : int array;
      (** BAGUETTE_PB_WAKE=keyed only (D-0342): parallel to [wslots], each slot's variable
          as its index in [wix] (the cell of [kp] and [kn] the advisor reads for it); built
          and replaced with [wslots] ([set_slots]), [[||]] under [watch]. *)
  mutable wnext : int;  (** where the next round of (a) starts, a variable of [wix] *)
  mutable whist : Store.history option;  (** (b): the trail at the choice *)
  mutable ap : int array;
      (** (a) only: the amount of the positive requirement of each variable, 0 for none *)
  mutable an : int array;  (** (a) only: the same for the negative one *)
  mutable wsum : int;  (** (a) only: the sum of [ap] and [an] over [wvars] *)
  mutable wmx : int;  (** (a) only: their largest *)
  mutable wtouch : int array;
      (** BAGUETTE_PB_WAKE=keyed (D-0344): the cells whose requirement a choice may have
          changed since the engine last took them ([take_touched]), [wnt] of them *)
  mutable wnt : int;  (** their number, [-1] for every cell *)
  mutable wfail : int array;
      (** BAGUETTE_PB_WAKE=keyed (D-0344): the cells whose key the engine found failed since
          the row's last run ([Propagator.watch_cells]'s [wc_fail]), [wnf] of them *)
  mutable wnf : int;  (** their number, [-1] when the failures are not all named *)
  mutable wvn : int;
      (** [wdelta] (D-0344): the requirement set is [wvars.(0 .. wvn - 1)], in no order,
          [wvars] of capacity the row's cells *)
  mutable wvpos : int array;  (** [wdelta]: each cell's index in [wvars], [-1] for none *)
  mutable wdelta : bool;
      (** packed with its keys ([watch_keys]): the engine follows its set by delta, so
          [wslots] is not kept and the choices touch cells *)
  mutable wdg : int;
      (** BAGUETTE_PB_COUNT_DIAG (D-0353): the row's record in the diagnosis, [-1] for none.
          Read and written by the diagnosis only. *)
  mutable pcur : int;
      (** PARTIAL COUNTING: where the next cell to count is looked for, round the cells *)
  mutable epos : int array;
      (** THE KEY COPY (D-0383): the engine's positions of this row's slot entries
          ([Propagator.key_copy]), [[||]] before the engine binds the row *)
  mutable ekc : Propagator.key_copy;  (** the engine's key copies, [kc_none] before *)
}

let watch_wanted =
  ref (!wake_mode = Wake_watch || !wake_mode = Wake_keyed || !wake_mode = Wake_count)

(* BAGUETTE_PB_LEN_DIAG=1 (D-0382): what the learned rows of the counting wake cost BY THEIR
   LENGTH, one `diag: pb-len` line per bucket of terms at exit (<= 10, 30, 50, 75, 100,
   more): the rows made, their asks by kind (a unit ask declined from the table, a counting
   ask, a watched ask of THE HYBRID and how it ended), the turns between counting and
   watching, the runs and those that moved the store, the groups (a)'s round visited, the
   open bounds taken again and the undo records applied. Counters only: read and written by
   the diagnosis, so the search is the same with or without it. *)
let len_diag = Propagator.len_diag

let ld_names =
  [|
    "rows";
    "terms";
    "tight";
    "unit_asks";
    "count_asks";
    "count_yes";
    "watch_asks";
    "watch_kept";
    "watch_to_count";
    "to_watch";
    "to_watch_failed";
    "count_runs";
    "count_runs_eff";
    "watch_runs";
    "watch_runs_eff";
    "round_groups";
    "choose_a";
    "open_bound";
    "undo_unit";
    "undo_row";
    "resync";
    "card";
    "visits";
  |]

let ld_k = Array.length ld_names
let ld = Array.make (6 * ld_k) 0

let[@inline] ld_bucket n =
  if n <= 10 then 0
  else if n <= 30 then 1
  else if n <= 50 then 2
  else if n <= 75 then 3
  else if n <= 100 then 4
  else 5

let ld_addn n k v =
  let i = (ld_bucket n * ld_k) + k in
  ld.(i) <- ld.(i) + v

(* by counting slot, the row's length (the unit asks and records reach the row by slot) *)
let ld_slot_n : int array ref = ref [||]

let ld_slot_set k n =
  if k >= Array.length !ld_slot_n then (
    let a = Array.make (Int.max 64 (2 * (k + 1))) 0 in
    Array.blit !ld_slot_n 0 a 0 (Array.length !ld_slot_n);
    ld_slot_n := a);
  !ld_slot_n.(k) <- n

let () =
  if len_diag then
    Propagator.kvisit :=
      fun slots nk ->
        for j = 0 to nk - 1 do
          let k = slots.(j) in
          if k >= 0 && k < Array.length !ld_slot_n then ld_addn !ld_slot_n.(k) 22 1
        done

let () =
  if len_diag then
    at_exit (fun () ->
        let lab = [| "1-10"; "11-30"; "31-50"; "51-75"; "76-100"; ">100" |] in
        for b = 0 to 5 do
          Printf.eprintf "diag: pb-len %s" lab.(b);
          for k = 0 to ld_k - 1 do
            Printf.eprintf " %s=%d" ld_names.(k) ld.((b * ld_k) + k)
          done;
          Printf.eprintf "\n%!"
        done)

(* BAGUETTE_PB_WAKE=count (D-0346): the rows count, "COUNTING PROPAGATION" below. A
   reference only so that test/unit/test_pb.ml can count under any setting (it then calls
   [count_hook] itself, as the engine would); the solver reads it, never writes it. *)
let count_on = ref (!wake_mode = Wake_count)

(* BAGUETTE_PB_HYBRID=on (D-0353): under BAGUETTE_PB_WAKE=count, a counting row far from
   propagation is WATCHED, its watch replaced inside the ask ("THE HYBRID" below); a
   reference so that test/unit/test_pb.ml can run under it. Off by default. *)
let hybrid_on =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_HYBRID" with
    | None | Some ("" | "0" | "off") -> false
    | Some ("1" | "on") -> true
    | Some v ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_PB_HYBRID=%S is not a setting. Use on or off." v);
        exit 2)

(* BAGUETTE_PB_COUNT_OPEN=on (D-0353): the open test, "THE OPEN TEST" below; a reference so
   that test/unit/test_pb.ml can run the counting test under it. Off by default. *)
let count_open =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_COUNT_OPEN" with
    | None | Some ("" | "0" | "off") -> false
    | Some ("1" | "on") -> true
    | Some v ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_PB_COUNT_OPEN=%S is not a setting. Use on or off." v);
        exit 2)

(* BAGUETTE_PB_PARTIAL=on (D-0382): PARTIAL COUNTING, the section of that name below: a
   counting row counts a part of its cells only, the others costing nothing, and the part
   grows inside an ask when the counter would say the row is near. It replaces THE HYBRID,
   which is off under it. A reference so that test/unit/test_pb.ml can run under it. Off by
   default. *)
let partial_on = Propagator.partial_drop

(* BAGUETTE_PB_PARTIAL_MARGIN (D-0382): the part's surplus, in hundredths of the degree. A
   part is counted until the slack reaches the largest count plus the larger of that count
   and this share of the degree (PARTIAL COUNTING below). 25 by default, a choice of this
   record's pilot, not a number measured elsewhere. *)
let partial_margin =
  ref
    (match
       Option.bind (Sys.getenv_opt "BAGUETTE_PB_PARTIAL_MARGIN") int_of_string_opt
     with
    | Some n when n >= 0 -> n
    | _ -> 25)

let () = if !partial_on then hybrid_on := false

(* BAGUETTE_PB_WAKE=keyed (D-0342): the group watch, its requirements handed to the engine
   as KEYS ([Propagator.inst_watch_keys]), so that the asks on its slots are answered in the
   engine's loop without the advisor's call (lib/core/engine.ml, "THE KEYED WATCH SET"). The
   same answers as [watch_advisor]'s, hence the same wakes, the same order and the same
   search as [watch]. *)
let keys_on = ref (!wake_mode = Wake_keyed || !wake_mode = Wake_count)

(* [keys_on] is a reference only so that test/unit/test_pb.ml can build the keys under any
   setting; the solver reads it, never writes it. *)
let keys_wanted () = !keys_on

(* D-0337: (b)'s false terms a falsifying entry at a time, with the integer terms of the
   single PB analysis (lib/core/pb_analysis.ml reads and checks them): under
   BAGUETTE_PB_TERMS=int, and under BAGUETTE_PB_ONLY=on unless BAGUETTE_PB_TERMS=lits (D-0337's
   addendum). *)
let batch_false =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_TERMS" with
    | Some "int" -> true
    | Some _ -> false
    | None -> (
        match Sys.getenv_opt "BAGUETTE_PB_ONLY" with
        | Some ("1" | "on") -> true
        | _ -> false))

(* The heap of (b)'s false terms, one candidate per group keyed by the trail position that
   falsified it, largest first: module scratch like [scratch], written before it is read
   by every choice. [hgrp] is [2 j] for variable [j]'s positive group, [2 j + 1] for its
   negative one. *)
let hkey = ref (Array.make 64 0)
let hgrp = ref (Array.make 64 0)

(* (b)'s amount per group, module scratch like [hkey] (one [Array.make] a choice before
   D-0338): every cell [choose_b] reads it wrote first in the same choice. *)
let bamt = ref (Array.make 64 0)

let rec hup k g i =
  let key = !hkey and grp = !hgrp in
  if i > 0 then
    let p = (i - 1) / 2 in
    if key.(p) < k then (
      key.(i) <- key.(p);
      grp.(i) <- grp.(p);
      hup k g p)
    else (
      key.(i) <- k;
      grp.(i) <- g)
  else (
    key.(i) <- k;
    grp.(i) <- g)

let rec hdown k g len i =
  let key = !hkey and grp = !hgrp in
  let l = (2 * i) + 1 in
  if l >= len then (
    key.(i) <- k;
    grp.(i) <- g)
  else
    let c = if l + 1 < len && key.(l + 1) > key.(l) then l + 1 else l in
    if key.(c) > k then (
      key.(i) <- key.(c);
      grp.(i) <- grp.(c);
      hdown k g len c)
    else (
      key.(i) <- k;
      grp.(i) <- g)

(* No engine's copies: a row the engine has not bound ([set_kp]). *)
let kc_none = { Propagator.kc_v = [||] }

let watch_of row =
  {
    wrow = row;
    wix = no_windex;
    kp = [||];
    kn = [||];
    cp = [||];
    cn = [||];
    wvars = [||];
    wslots = [||];
    wcell = [||];
    wcase = 0;
    wnext = 0;
    whist = None;
    ap = [||];
    an = [||];
    wsum = 0;
    wmx = 0;
    wtouch = [||];
    wnt = -1;
    wfail = [||];
    wnf = -1;
    wvn = 0;
    wvpos = [||];
    wdelta = false;
    cc = [||];
    ctb = 0;
    cu = [||];
    cord = [||];
    cslot = -1;
    cbase = 0;
    cstale = false;
    cgen = -1;
    cob = 0;
    cob_len = -1;
    cob_wit = Store.dummy_entry;
    wdg = -1;
    pcur = 0;
    epos = [||];
    ekc = kc_none;
  }

(* THE KEY COPY (D-0383, [Propagator.key_copy]): every write of a key goes through [set_kp] or
   [set_kn], which writes the copy the engine keeps beside the cell's slot entry on that side
   ([epos.(2 j + 1)] the upper entry, [epos.(2 j)] the lower one, [-1] for none) when the
   engine has bound the row ([epos] not empty) and the entry exists. So the engine answers an
   ask from the copy without reading the row's key array, and the copy is the key at every ask.
   Two writes do not come here: the engine's own copy after [unit_decline] (it knows the
   position) and the undo of a UNIT record, which has the slot and not the row and writes
   through the slot's binding ([cbpos], [cbkc], [gl_undo]). A write of the same value is
   still a write; [count_resync_all] skips the unchanged keys, so that a run's recount
   writes through only the keys it moved. *)
let[@inline] key_through s j up v =
  let ep = s.epos in
  if Array.length ep > 0 then
    let p = Array.unsafe_get ep ((2 * j) + up) in
    if p >= 0 then
      Array.unsafe_set
        (Array.unsafe_get s.ekc.Propagator.kc_v
           ((3 * Array.unsafe_get s.wix.wvar j) + 1 + up))
        p v

let[@inline] set_kp s j v =
  Array.unsafe_set s.kp j v;
  key_through s j 1 v

let[@inline] set_kn s j v =
  Array.unsafe_set s.kn j v;
  key_through s j 0 v

(* THE COUNTING TABLE (D-0363): every counting row's numbers an ask reads, by slot, [cw] ints a
   slot: the slack, [cmx], the epoch, ELIG (the undo generation [cgen] while the row counts
   and is not stale, [-1] otherwise: an ask may be declined from the table iff it is the
   current generation) and the degree. Read by [unit_decline] without the row ("THE UNIT
   ASK"), and by every other reader through the row's [cslot]. A slot is taken when a row
   first counts ([slot_alloc]) and given back when the engine removes the row
   ([Propagator.watch_cells]' [wc_remove], [slot_free]); a slot given back may be taken by
   another row, whose epochs are new numbers ([cepoch]), so a record of the row before is
   never applied to it. The table holds no row: an evicted row is reachable only as D-0360's
   LIFETIME says. *)
let cw = 8
let ctab : int array ref = ref [||]

(* By slot, the row's two key arrays ([2 k] [kp], [2 k + 1] [kn]): what a unit record's undo
   writes back, reached without the row (and without a pointer in the record, whose store
   would be a write barrier per record). *)
let ckeys : int array array ref = ref [||]

(* By slot, the engine's binding of the row (THE KEY COPY, D-0383): its entry positions
   ([epos]) and the engine's copies ([ekc]), for the undo of a unit record, which writes the
   key back without the row. [[||]] and [kc_none] while unbound. *)
let cbpos : int array array ref = ref [||]
let cbkc : Propagator.key_copy array ref = ref [||]
let cnext = ref 0
let cfree : int list ref = ref []
let cepoch = ref 0

(* A counting row's numbers (bounds-checked: a row reads them only once it has a slot). *)
let[@inline] cslack s = !ctab.(s.cslot * cw)
let[@inline] set_cslack s v = !ctab.(s.cslot * cw) <- v
let[@inline] cmx s = !ctab.((s.cslot * cw) + 1)
let[@inline] set_cmx s v = !ctab.((s.cslot * cw) + 1) <- v

(* PARTIAL COUNTING (D-0382): in the table beside the slack, the row's REGIME ([1] partial,
   [0] exact, the only one without BAGUETTE_PB_PARTIAL), the number of its cells not counted,
   and FAR, the slack from which an exact row turns partial ([max_int]: never). *)
let[@inline] preg s = Array.unsafe_get !ctab ((s.cslot * cw) + 5)
let[@inline] set_preg s v = !ctab.((s.cslot * cw) + 5) <- v
let[@inline] ppout s = !ctab.((s.cslot * cw) + 6)
let[@inline] set_ppout s v = !ctab.((s.cslot * cw) + 6) <- v
let[@inline] set_pfar s v = !ctab.((s.cslot * cw) + 7) <- v

(* The row's epoch; [-1] before it counts. *)
let[@inline] cep s = if s.cslot < 0 then -1 else !ctab.((s.cslot * cw) + 2)

(* A new epoch for [s]: a number no epoch has had. *)
let new_epoch s =
  incr cepoch;
  !ctab.((s.cslot * cw) + 2) <- !cepoch

(* ELIG brought to the row's [wcase], [cstale] and [cgen], after any write of one of them. *)
let sync_elig s =
  if s.cslot >= 0 then
    Array.unsafe_set !ctab
      ((s.cslot * cw) + 3)
      (if s.wcase = 4 && not s.cstale then s.cgen else -1)

let slot_alloc s =
  let k =
    match !cfree with
    | k :: rest ->
        cfree := rest;
        k
    | [] ->
        let k = !cnext in
        incr cnext;
        if cw * (k + 1) > Array.length !ctab then (
          let a = Array.make (Int.max (64 * cw) (2 * cw * (k + 1))) 0 in
          Array.blit !ctab 0 a 0 (Array.length !ctab);
          ctab := a;
          let ks = Array.make (2 * (Array.length a / cw)) [||] in
          Array.blit !ckeys 0 ks 0 (Array.length !ckeys);
          ckeys := ks;
          let bp = Array.make (Array.length a / cw) [||] in
          Array.blit !cbpos 0 bp 0 (Array.length !cbpos);
          cbpos := bp;
          let bk = Array.make (Array.length a / cw) kc_none in
          Array.blit !cbkc 0 bk 0 (Array.length !cbkc);
          cbkc := bk);
        k
  in
  !ckeys.(2 * k) <- s.kp;
  !ckeys.((2 * k) + 1) <- s.kn;
  !cbpos.(k) <- s.epos;
  !cbkc.(k) <- s.ekc;
  let b = k * cw in
  Array.fill !ctab b cw 0;
  Array.unsafe_set !ctab (b + 3) (-1);
  Array.unsafe_set !ctab (b + 4) s.wrow.degree;
  Array.unsafe_set !ctab (b + 7) max_int;
  if len_diag then ld_slot_set k s.wrow.n_terms;
  s.cslot <- k

(* The engine removed the row: its slot is free, its numbers dead (ELIG [-1]); [cslot] is
   kept, so that the undo's epoch test reads a slot, whoever has it now. *)
let slot_free s =
  if s.cslot >= 0 then (
    Array.unsafe_set !ctab ((s.cslot * cw) + 3) (-1);
    Array.unsafe_set !ctab ((s.cslot * cw) + 2) (-1);
    !ckeys.(2 * s.cslot) <- [||];
    !ckeys.((2 * s.cslot) + 1) <- [||];
    !cbpos.(s.cslot) <- [||];
    !cbkc.(s.cslot) <- kc_none;
    cfree := s.cslot :: !cfree);
  (* the engine removed the row: nothing of it is written through any more (D-0383) *)
  s.epos <- [||];
  s.ekc <- kc_none

(* In a run [a, b) sorted by threshold ascending, the shortest weak end of amount at least
   [need] (which the run's non-false part [a, q) or [q, b) reaches): positive, the end [e]
   of [a, e); negative, the start [e] of [e, b).
   The end falls between two thresholds (D-0373). The requirement it makes is keyed by the
   threshold at the cut ([kp] the last one kept, [kn] the first), and that key keeps every
   term AT its threshold non-false, so a cut inside a run of one repeated threshold moves
   to the run's far side, and the amount stored with the key ([ap], [an], D-0338) is the
   amount the key watches, the one [check_amounts] recomputes by a binary search on the
   threshold. Only a row naming a literal twice repeats a threshold: [Learned.make] merges
   repeats, so on the solver's rows the test below is one comparison that fails and the
   cut is the binary search's. The random rows of test/unit/test_pb.ml repeat literals;
   before D-0373 the cut stopped inside the repeat and stored a part, a lower bound of the
   amount watched (sound, the condition only harder to reach), which the check refused. *)
let pos_end t w a q need =
  let c = w.wcum in
  let lo = ref (a + 1) and hi = ref q in
  while !lo < !hi do
    let m = (!lo + !hi) lsr 1 in
    if c.(m) - c.(a) >= need then hi := m else lo := m + 1
  done;
  let e = !lo in
  let k = t.kv.(w.wterm.(e - 1)) in
  if e < q && t.kv.(w.wterm.(e)) = k then first_above t w e q k else e

let neg_start t w q b need =
  let c = w.wcum in
  let lo = ref q and hi = ref (b - 1) in
  while !lo < !hi do
    let m = (!lo + !hi + 1) lsr 1 in
    if c.(b) - c.(m) >= need then lo := m else hi := m - 1
  done;
  let e = !lo in
  let k = t.kv.(w.wterm.(e)) in
  if e > q && t.kv.(w.wterm.(e - 1)) = k then first_above t w q e (k - 1) else e

(* The variables a choice gave a requirement, collected by [choose] in [wbuf] (module
   scratch, written before it is read by every choice), and their slots: a variable's
   lower slot [3 x + 1] before its upper one [3 x + 2], the variables ascending ([wvar] is),
   so the slots come out sorted and distinct, as the engine wants them. A new slot array
   only when the set changed, so that the engine's physical test skips its merge. *)
let wbuf = ref (Array.make 64 0)

let wbuf_add k j =
  if k >= Array.length !wbuf then (
    let b = Array.make (2 * k) 0 in
    Array.blit !wbuf 0 b 0 k;
    wbuf := b);
  !wbuf.(k) <- j

(* [wbuf.(0 .. nvars - 1)] ascending, but for [(a)]'s round: [wbuf.(0 .. nk - 1)] ascending
   (the kept ones), then the round's additions in round order from [start], so an ascending
   run of variables [>= start] and one [< start]. Merged here, without a sort. *)
let sorted_vars nvars ~nk ~start =
  let b = !wbuf in
  if nk = nvars then Array.sub b 0 nvars
  else
    let out = Array.make nvars 0 in
    (* the additions sorted: their part below [start], then their part from it *)
    let split = ref nk in
    while !split < nvars && b.(!split) >= start do
      incr split
    done;
    let add_at q =
      if q < nvars - !split then b.(!split + q) else b.(nk + q - (nvars - !split))
    in
    let na = nvars - nk in
    let i = ref 0 and q = ref 0 and o = ref 0 in
    while !o < nvars do
      if !q >= na || (!i < nk && b.(!i) < add_at !q) then (
        out.(!o) <- b.(!i);
        incr i)
      else (
        out.(!o) <- add_at !q;
        incr q);
      incr o
    done;
    out

(* THE REQUIREMENT SET WITHOUT ORDER (D-0344), for a row followed by delta ([wdelta]): the
   engine no longer reads it as a sorted slot array, so a cell enters and leaves it in O(1)
   ([wvpos]) where a change rebuilt the sorted array ([sorted_vars]) and listed every kept
   cell again (8 % of qr72's instructions after change 7). The set's members and the
   choices are the same; only [set_slots], under [watch], reads the order. *)
let wv_len s =
  if s.wcase = 4 then Array.length s.wix.wvar
  else if s.wdelta then s.wvn
  else Array.length s.wvars

let wv_mem s j =
  s.wcase = 4
  || if s.wdelta then s.wvpos.(j) >= 0 else Array.exists (fun v -> v = j) s.wvars

(* The [i]th cell of the set: a counting row's set is every cell, in order (D-0348). *)
let wv_get s i = if s.wcase = 4 then i else s.wvars.(i)

let wv_add s j =
  if s.wvpos.(j) < 0 then (
    s.wvars.(s.wvn) <- j;
    s.wvpos.(j) <- s.wvn;
    s.wvn <- s.wvn + 1)

let wv_remove s j =
  let p = s.wvpos.(j) in
  if p >= 0 then (
    let last = s.wvn - 1 in
    let k = s.wvars.(last) in
    s.wvars.(p) <- k;
    s.wvpos.(k) <- p;
    s.wvpos.(j) <- -1;
    s.wvn <- last)

let wv_clear s =
  for i = 0 to s.wvn - 1 do
    s.wvpos.(s.wvars.(i)) <- -1
  done;
  s.wvn <- 0

let set_slots s (vars : int array) =
  let w = s.wix in
  let ns = ref 0 in
  (* plain loops: the two closures this was were a tenth of H_qr72_bag_def's run (D-0338) *)
  for i = 0 to Array.length vars - 1 do
    let j = Array.unsafe_get vars i in
    if Array.unsafe_get s.kp j <> min_int then incr ns;
    if Array.unsafe_get s.kn j <> max_int then incr ns
  done;
  let ns = !ns in
  s.wvars <- vars;
  (* The slots, [watch_lo x] then [watch_hi x] per variable, compared with the last ones in
     place: a new array only when the set changed, which is what the engine's merge reads
     ([Engine.sync_watch_set]). Under BAGUETTE_PB_WAKE=keyed each slot's cell beside it
     (D-0342). *)
  let old = s.wslots in
  let same = ref (Array.length old = ns) and b = ref 0 and i = ref 0 in
  while !same && !i < Array.length vars do
    let j = Array.unsafe_get vars !i in
    let x3 = 3 * Array.unsafe_get w.wvar j in
    if Array.unsafe_get s.kn j <> max_int then (
      if Array.unsafe_get old !b <> x3 + 1 then same := false;
      incr b);
    if Array.unsafe_get s.kp j <> min_int then (
      if Array.unsafe_get old !b <> x3 + 2 then same := false;
      incr b);
    incr i
  done;
  if not !same then (
    let keyed = keys_wanted () in
    let slots = Array.make ns 0 and cells = if keyed then Array.make ns 0 else [||] in
    let b = ref 0 in
    for i = 0 to Array.length vars - 1 do
      let j = Array.unsafe_get vars i in
      let x = Var.of_int (Array.unsafe_get w.wvar j) in
      if Array.unsafe_get s.kn j <> max_int then (
        Array.unsafe_set slots !b (Propagator.watch_lo x);
        if keyed then Array.unsafe_set cells !b j;
        incr b);
      if Array.unsafe_get s.kp j <> min_int then (
        Array.unsafe_set slots !b (Propagator.watch_hi x);
        if keyed then Array.unsafe_set cells !b j;
        incr b)
    done;
    s.wslots <- slots;
    s.wcell <- cells)

(* The postcondition of a choice, checked under BAGUETTE_DEBUG and by test_pb.ml: the
   variables listed are those with a requirement, each requirement names a threshold of its
   run; (a) every requirement holds and the amounts reach the condition; (b) every non-false
   term is required, every false required term was falsified at or after every false
   unrequired one, and the amounts reach the condition unless every term is required. *)
let watch_ok s store =
  let t = s.wrow and w = s.wix in
  let nv = Array.length w.wvar and c = w.wcum in
  s.wcase = 0
  ||
  let sum = ref 0 and mx = ref 0 and ok = ref true in
  let all = ref true in
  let last_req = ref max_int and first_unreq = ref min_int in
  for j = 0 to nv - 1 do
    let x = Var.of_int w.wvar.(j) in
    let d = Store.get store x in
    let p0 = w.wfirst.(2 * j)
    and p1 = w.wfirst.((2 * j) + 1)
    and p2 = w.wfirst.((2 * j) + 2) in
    let e = first_above t w p0 p1 s.kp.(j) and f = first_above t w p1 p2 (s.kn.(j) - 1) in
    if s.kp.(j) <> min_int && (e = p0 || t.kv.(w.wterm.(e - 1)) <> s.kp.(j)) then
      ok := false;
    if s.kn.(j) <> max_int && (f = p2 || t.kv.(w.wterm.(f)) <> s.kn.(j)) then ok := false;
    let rp = c.(e) - c.(p0) and rn = c.(p2) - c.(f) in
    sum := !sum + rp + rn;
    mx := Int.max !mx (Int.max rp rn);
    if e < p1 || f > p1 then all := false;
    let q = first_above t w p0 p1 d.Domain.hi and r = first_above t w p1 p2 d.Domain.lo in
    (match s.wcase with
    | 1 -> if e > q || f < r then ok := false
    | 2 ->
        if e < q || f > r then ok := false;
        for p = q to p1 - 1 do
          let pos = Store.hi_below store x t.kv.(w.wterm.(p)) in
          if p < e then last_req := Int.min !last_req pos
          else first_unreq := Int.max !first_unreq pos
        done;
        for p = p1 to r - 1 do
          let pos = Store.lo_at_least store x t.kv.(w.wterm.(p)) in
          if p >= f then last_req := Int.min !last_req pos
          else first_unreq := Int.max !first_unreq pos
        done
    | _ -> ());
    let has = s.kp.(j) <> min_int || s.kn.(j) <> max_int in
    if has <> wv_mem s j then ok := false;
    if
      (not s.wdelta) && j > 0
      && j < Array.length s.wvars
      && s.wvars.(j - 1) >= s.wvars.(j)
    then ok := false
  done;
  !ok
  && (s.wcase = 3
     || s.wcase = 2
        && (!all || !first_unreq <= !last_req)
        && (!all || !sum - !mx >= t.degree)
     || (s.wcase = 1 && !sum - !mx >= t.degree))

let check_watch s store =
  Debug.check "D-0333: the group watch meets its condition" (fun () -> watch_ok s store)

(* (a)'s stored amounts (D-0338) are those a binary search gives for each requirement, and
   [wsum] and [wmx] their sum and largest. *)
let check_amounts s =
  Debug.check "D-0338: (a)'s stored amounts are its requirements'" (fun () ->
      let t = s.wrow and w = s.wix in
      let c = w.wcum in
      let sum = ref 0 and mx = ref 0 and ok = ref true in
      Array.iter
        (fun j ->
          let p0 = w.wfirst.(2 * j)
          and p1 = w.wfirst.((2 * j) + 1)
          and p2 = w.wfirst.((2 * j) + 2) in
          let rp =
            if s.kp.(j) = min_int then 0 else c.(first_above t w p0 p1 s.kp.(j)) - c.(p0)
          and rn =
            if s.kn.(j) = max_int then 0
            else c.(p2) - c.(first_above t w p1 p2 (s.kn.(j) - 1))
          in
          if rp <> s.ap.(j) || rn <> s.an.(j) then ok := false;
          sum := !sum + rp + rn;
          mx := Int.max !mx (Int.max rp rn))
        (Array.sub s.wvars 0 (wv_len s));
      !ok && !sum = s.wsum && !mx = s.wmx)

(* THE WATCH SET BY DELTA (D-0344), under BAGUETTE_PB_WAKE=keyed. Every cell whose [kp] or
   [kn] a choice writes is TOUCHED, and the engine, after the run, reads the touched cells
   alone ([Propagator.watch_cells]'s [wc_take], [Engine.sync_keyed]): a cell has its upper
   slot iff [kp] holds a threshold and its lower one iff [kn] does, so the engine's index
   follows the set without the requirement and slot arrays rebuilt at each change and merged
   (a run that changed the set rebuilt [wvars]'s slots and the engine merged the whole set:
   D-0344 section 7 measured 85 to 94 % of the runs changing it, the rebuild 11 % of hrc's
   instructions and 23 % of qr72's). The set, the asks and the wakes are the same, so the
   search is. More touches than cells, and the (b) and whole choices, touch every cell. *)
let touch s j =
  let n = s.wnt in
  if s.wdelta && n >= 0 then
    if n >= Array.length s.wix.wvar then s.wnt <- -1
    else (
      if n >= Array.length s.wtouch then (
        let b = Array.make (Int.max 8 (2 * n)) 0 in
        Array.blit s.wtouch 0 b 0 n;
        s.wtouch <- b);
      Array.unsafe_set s.wtouch n j;
      s.wnt <- n + 1)

let touch_all s = s.wnt <- -1

(* THE FAILURES NAMED BY THE ENGINE (D-0344): a keyed ask answered yes names the cell whose
   requirement failed ([report_fail]); a run the engine makes without an ask says the
   failures are not all named ([report_full]). A run of an (a) choice then rereads only the
   named cells' requirements ([choose_a]'s [fails]) where it reread every kept requirement:
   the others held at the end of the last run (every run ends on a choice that read them
   all, or on (a) itself) and nothing asked falsified them. An empty list is read as "not
   named" (a run nothing asked for). BAGUETTE_DEBUG checks after such a run that every kept
   requirement holds. *)
let report_fail s c =
  let n = s.wnf in
  if n >= 0 then
    if n >= Array.length s.wix.wvar then s.wnf <- -1
    else (
      if n >= Array.length s.wfail then (
        let b = Array.make (Int.max 8 (2 * n)) 0 in
        Array.blit s.wfail 0 b 0 n;
        s.wfail <- b);
      Array.unsafe_set s.wfail n c;
      s.wnf <- n + 1)

let report_full s = s.wnf <- -1

let take_touched s f =
  let n = s.wnt in
  if n < 0 then
    for j = 0 to Array.length s.wix.wvar - 1 do
      f j
    done
  else
    for k = 0 to n - 1 do
      f (Array.unsafe_get s.wtouch k)
    done;
  s.wnt <- 0

(* The slots and their cells as [set_slots] builds them, from [wvars], [kp] and [kn]: what
   the engine's index holds under BAGUETTE_PB_WAKE=keyed, where [wslots] is not kept
   (test/unit/test_pb.ml and the debug checks read it here). *)
let watch_slots s =
  let w = s.wix in
  let sl = ref [] in
  for i = 0 to wv_len s - 1 do
    let j = wv_get s i in
    let x = Var.of_int w.wvar.(j) in
    if s.kn.(j) <> max_int then sl := (Propagator.watch_lo x, j) :: !sl;
    if s.kp.(j) <> min_int then sl := (Propagator.watch_hi x, j) :: !sl
  done;
  let l = List.rev !sl in
  (Array.of_list (List.map fst l), Array.of_list (List.map snd l))

(* The requirement set after a choice: [vars] its cells, ascending. Under [keyed] the slots
   are the engine's to follow from the touched cells (a row packed with its keys);
   otherwise [set_slots]. *)
let set_vars s vars = if s.wdelta then s.wvars <- vars else set_slots s vars

(* THE CHOICE (the section above), (a): [true] when it reached the condition. When it did
   not, the requirements are half made and [choose_b] must follow before any ask. *)
let choose_a ?(fails = -1) ?(named_all = true) s store =
  let t = s.wrow and w = s.wix in
  let nv = Array.length w.wvar and c = w.wcum and kv = t.kv and wt = w.wterm in
  let degree = t.degree in
  let sum = ref 0 and mx = ref 0 in
  let enough () = !sum - !mx >= degree in
  let take a =
    sum := !sum + a;
    if a > !mx then mx := a
  in
  (* (a)'s kept requirements: those of the last (a) choice that hold, listed in [wbuf]
     (ascending, as [wvars] is), with their stored amounts (D-0338: the section above).
     After (b), every requirement goes. *)
  let nk = ref 0 and dropped = ref (s.wcase <> 1) in
  let old = s.wvars in
  if s.wcase = 1 then (
    sum := s.wsum;
    mx := s.wmx;
    let lost_max = ref false in
    let drop a =
      sum := !sum - a;
      if a = !mx then lost_max := true;
      dropped := true
    in
    if s.wdelta then (
      (* the set without order: a cell left with no requirement leaves it (D-0344) *)
      if fails < 0 then
        for i = s.wvn - 1 downto 0 do
          let j = Array.unsafe_get s.wvars i in
          let d = Store.get store (Var.of_int (Array.unsafe_get w.wvar j)) in
          if s.kp.(j) <> min_int && d.Domain.hi < s.kp.(j) then (
            drop s.ap.(j);
            s.ap.(j) <- 0;
            set_kp s j min_int;
            touch s j);
          if s.kn.(j) <> max_int && d.Domain.lo >= s.kn.(j) then (
            drop s.an.(j);
            s.an.(j) <- 0;
            set_kn s j max_int;
            touch s j);
          if s.kp.(j) = min_int && s.kn.(j) = max_int then wv_remove s j
        done
      else (
        for k = 0 to fails - 1 do
          let j = Array.unsafe_get s.wfail k in
          if s.wvpos.(j) >= 0 then (
            let d = Store.get store (Var.of_int (Array.unsafe_get w.wvar j)) in
            if s.kp.(j) <> min_int && d.Domain.hi < s.kp.(j) then (
              drop s.ap.(j);
              s.ap.(j) <- 0;
              set_kp s j min_int;
              touch s j);
            if s.kn.(j) <> max_int && d.Domain.lo >= s.kn.(j) then (
              drop s.an.(j);
              s.an.(j) <- 0;
              set_kn s j max_int;
              touch s j);
            if s.kp.(j) = min_int && s.kn.(j) = max_int then wv_remove s j)
        done;
        if named_all then
          Debug.check "D-0344: every requirement no failure named still holds" (fun () ->
              let ok = ref true in
              for i = 0 to s.wvn - 1 do
                let j = s.wvars.(i) in
                let d = Store.get store (Var.of_int w.wvar.(j)) in
                if
                  (s.kp.(j) <> min_int && d.Domain.hi < s.kp.(j))
                  || (s.kn.(j) <> max_int && d.Domain.lo >= s.kn.(j))
                then ok := false
              done;
              !ok));
      if !lost_max then (
        mx := 0;
        for i = 0 to s.wvn - 1 do
          let j = Array.unsafe_get s.wvars i in
          if s.ap.(j) > !mx then mx := s.ap.(j);
          if s.an.(j) > !mx then mx := s.an.(j)
        done))
    else (
      (* Rereading a requirement is written out twice, in the loop over every kept one and in
         the loop over the named failures, rather than called: a closure here costs the run
         2 to 4 % (its captured counters go to the heap). *)
      if fails < 0 then
        for i = 0 to Array.length old - 1 do
          let j = Array.unsafe_get old i in
          let d = Store.get store (Var.of_int (Array.unsafe_get w.wvar j)) in
          if s.kp.(j) <> min_int && d.Domain.hi < s.kp.(j) then (
            drop s.ap.(j);
            s.ap.(j) <- 0;
            set_kp s j min_int;
            touch s j);
          if s.kn.(j) <> max_int && d.Domain.lo >= s.kn.(j) then (
            drop s.an.(j);
            s.an.(j) <- 0;
            set_kn s j max_int;
            touch s j);
          if s.kp.(j) <> min_int || s.kn.(j) <> max_int then (
            wbuf_add !nk j;
            incr nk)
        done
      else (
        for k = 0 to fails - 1 do
          let j = Array.unsafe_get s.wfail k in
          let d = Store.get store (Var.of_int (Array.unsafe_get w.wvar j)) in
          if s.kp.(j) <> min_int && d.Domain.hi < s.kp.(j) then (
            drop s.ap.(j);
            s.ap.(j) <- 0;
            set_kp s j min_int;
            touch s j);
          if s.kn.(j) <> max_int && d.Domain.lo >= s.kn.(j) then (
            drop s.an.(j);
            s.an.(j) <- 0;
            set_kn s j max_int;
            touch s j)
        done;
        if named_all then
          Debug.check "D-0344: every requirement no failure named still holds" (fun () ->
              Array.for_all
                (fun j ->
                  let d = Store.get store (Var.of_int w.wvar.(j)) in
                  (s.kp.(j) = min_int || d.Domain.hi >= s.kp.(j))
                  && (s.kn.(j) = max_int || d.Domain.lo < s.kn.(j)))
                old);
        for i = 0 to Array.length old - 1 do
          let j = Array.unsafe_get old i in
          if s.kp.(j) <> min_int || s.kn.(j) <> max_int then (
            wbuf_add !nk j;
            incr nk)
        done);
      (* the largest again, over the kept ones, when a requirement of that amount went *)
      if !lost_max then (
        mx := 0;
        for i = 0 to !nk - 1 do
          let j = Array.unsafe_get !wbuf i in
          if s.ap.(j) > !mx then mx := s.ap.(j);
          if s.an.(j) > !mx then mx := s.an.(j)
        done)))
  else if s.wdelta then (
    for i = 0 to s.wvn - 1 do
      let j = Array.unsafe_get s.wvars i in
      set_kp s j min_int;
      set_kn s j max_int;
      touch s j
    done;
    wv_clear s)
  else
    for i = 0 to Array.length old - 1 do
      let j = Array.unsafe_get old i in
      set_kp s j min_int;
      set_kn s j max_int;
      touch s j
    done;
  let na = ref !nk in
  (* (a)'s round: each group without a requirement, at its whole non-false amount, the
     last one at the shortest weak end that reaches the condition. *)
  let j = ref s.wnext and cnt = ref 0 in
  while (not (enough ())) && !cnt < nv do
    let jj = !j in
    let p0 = w.wfirst.(2 * jj)
    and p1 = w.wfirst.((2 * jj) + 1)
    and p2 = w.wfirst.((2 * jj) + 2) in
    let kp0 = s.kp.(jj) and kn0 = s.kn.(jj) in
    (* D-0344: a group required on every side it has is passed without reading its
       variable (most of the round on rows whose watch is most of the row) *)
    if (p1 > p0 && kp0 = min_int) || (p2 > p1 && kn0 = max_int) then (
      let d = Store.get store (Var.of_int w.wvar.(jj)) in
      let had = kp0 <> min_int || kn0 <> max_int in
      (if p1 > p0 && s.kp.(jj) = min_int then
         let q = first_above t w p0 p1 d.Domain.hi in
         let a = c.(q) - c.(p0) in
         if a > 0 then
           let need = degree - (!sum - !mx) in
           if need <= a && need <= !mx then (
             let e = pos_end t w p0 q need in
             set_kp s jj kv.(wt.(e - 1));
             s.ap.(jj) <- c.(e) - c.(p0);
             take s.ap.(jj))
           else (
             set_kp s jj kv.(wt.(q - 1));
             s.ap.(jj) <- a;
             take a));
      (if (not (enough ())) && p2 > p1 && s.kn.(jj) = max_int then
         let q = first_above t w p1 p2 d.Domain.lo in
         let a = c.(p2) - c.(q) in
         if a > 0 then
           let need = degree - (!sum - !mx) in
           if need <= a && need <= !mx then (
             let e = neg_start t w q p2 need in
             set_kn s jj kv.(wt.(e));
             s.an.(jj) <- c.(p2) - c.(e);
             take s.an.(jj))
           else (
             set_kn s jj kv.(wt.(q));
             s.an.(jj) <- a;
             take a));
      if (not had) && (s.kp.(jj) <> min_int || s.kn.(jj) <> max_int) then
        if s.wdelta then wv_add s jj
        else (
          wbuf_add !na jj;
          incr na);
      if s.kp.(jj) <> kp0 || s.kn.(jj) <> kn0 then touch s jj);
    incr cnt;
    j := if jj + 1 = nv then 0 else jj + 1
  done;
  if len_diag then (
    ld_addn t.n_terms 15 !cnt;
    ld_addn t.n_terms 16 1);
  if enough () then (
    s.wcase <- 1;
    sync_elig s;
    s.wsum <- !sum;
    s.wmx <- !mx;
    let start = s.wnext in
    s.wnext <- !j;
    s.whist <- None;
    (* every requirement held and none was added: the same slots *)
    if (not s.wdelta) && (!dropped || !na > !nk) then
      set_vars s (sorted_vars !na ~nk:!nk ~start);
    if Debug.enabled then (
      (* an ask of THE HYBRID that names one failure may keep a requirement an older entry
         of its walk falsified, which that entry's ask drops before the walk ends ("THE
         HYBRID"): the postcondition over the store is not this ask's *)
      if named_all then check_watch s store;
      check_amounts s);
    true)
  else false

(* (b): every group's whole non-false part, then false terms latest falsified first. *)
let choose_b s store =
  let t = s.wrow and w = s.wix in
  let nv = Array.length w.wvar and c = w.wcum and kv = t.kv and wt = w.wterm in
  let degree = t.degree in
  let sum = ref 0 and mx = ref 0 in
  let enough () = !sum - !mx >= degree in
  let take a =
    sum := !sum + a;
    if a > !mx then mx := a
  in
  (if Array.length !hkey < 2 * nv then (
     hkey := Array.make (2 * nv) 0;
     hgrp := Array.make (2 * nv) 0;
     bamt := Array.make (2 * nv) 0);
   let amt = !bamt in
   let len = ref 0 in
   let push k g =
     hup k g !len;
     incr len
   in
   (* group [g]'s requirement grows by [inc] *)
   let grow g inc =
     amt.(g) <- amt.(g) + inc;
     sum := !sum + inc;
     if amt.(g) > !mx then mx := amt.(g)
   in
   for jj = 0 to nv - 1 do
     let x = Var.of_int w.wvar.(jj) in
     let d = Store.get store x in
     let p0 = w.wfirst.(2 * jj)
     and p1 = w.wfirst.((2 * jj) + 1)
     and p2 = w.wfirst.((2 * jj) + 2) in
     (* (a)'s amounts are zero outside (a), a failed round's included *)
     s.ap.(jj) <- 0;
     s.an.(jj) <- 0;
     let q = first_above t w p0 p1 d.Domain.hi in
     set_kp s jj (if q > p0 then kv.(wt.(q - 1)) else min_int);
     s.cp.(jj) <- s.kp.(jj);
     amt.(2 * jj) <- c.(q) - c.(p0);
     take amt.(2 * jj);
     if q < p1 then push (Store.hi_below store x kv.(wt.(q))) (2 * jj);
     let r = first_above t w p1 p2 d.Domain.lo in
     set_kn s jj (if r < p2 then kv.(wt.(r)) else max_int);
     s.cn.(jj) <- s.kn.(jj);
     amt.((2 * jj) + 1) <- c.(p2) - c.(r);
     take amt.((2 * jj) + 1);
     if r > p1 then push (Store.lo_at_least store x kv.(wt.(r - 1))) ((2 * jj) + 1)
   done;
   while (not (enough ())) && !len > 0 do
     let g = !hgrp.(0) and key = !hkey.(0) in
     decr len;
     if !len > 0 then hdown !hkey.(!len) !hgrp.(!len) !len 0;
     let jj = g / 2 in
     let x = Var.of_int w.wvar.(jj) in
     let p0 = w.wfirst.(2 * jj)
     and p1 = w.wfirst.((2 * jj) + 1)
     and p2 = w.wfirst.((2 * jj) + 2) in
     (* With the integer terms ([batch_false], D-0337) a group's false terms are taken a falsifying
        ENTRY at a time: the entry at [key] moved the bound over a run of thresholds, all
        falsified at [key], so the order stays latest first (ties at one position). *)
     let entry_bound upper =
       if !batch_false && key <> Store.no_support then
         let e = Store.trail_entry store key in
         Some (if upper then Domain.hi e.Store.old else Domain.lo e.Store.old)
       else None
     in
     if g land 1 = 0 then (
       (* the next false positive term, just above the requirement *)
       let e = if s.kp.(jj) = min_int then p0 else first_above t w p0 p1 s.kp.(jj) in
       let e' =
         match entry_bound true with
         | Some h0 when h0 > kv.(wt.(e)) -> first_above t w e p1 h0
         | _ -> first_above t w e p1 kv.(wt.(e))
       in
       set_kp s jj kv.(wt.(e' - 1));
       grow g (c.(e') - c.(e));
       if e' < p1 then push (Store.hi_below store x kv.(wt.(e'))) g)
     else
       let e =
         if s.kn.(jj) = max_int then p2 else first_above t w p1 p2 (s.kn.(jj) - 1)
       in
       let e' =
         match entry_bound false with
         | Some l0 when l0 < kv.(wt.(e - 1)) - 1 -> first_above t w p1 e l0
         | _ -> first_above t w p1 e (kv.(wt.(e - 1)) - 1)
       in
       set_kn s jj kv.(wt.(e'));
       grow g (c.(e) - c.(e'));
       if e' > p1 then push (Store.lo_at_least store x kv.(wt.(e' - 1))) g
   done;
   s.wcase <- 2;
   sync_elig s;
   s.whist <- Some (Store.history store);
   touch_all s;
   if s.wdelta then (
     wv_clear s;
     for jj = 0 to nv - 1 do
       if s.kp.(jj) <> min_int || s.kn.(jj) <> max_int then wv_add s jj
     done)
   else
     let m = ref 0 in
     for jj = 0 to nv - 1 do
       if s.kp.(jj) <> min_int || s.kn.(jj) <> max_int then (
         wbuf_add !m jj;
         incr m)
     done;
     set_vars s (Array.sub !wbuf 0 !m));
  if Debug.enabled then check_watch s store

let choose s store = if not (choose_a s store) then choose_b s store

(* Every group whole, once: the rows whose sums may overflow. *)
let choose_whole s =
  let t = s.wrow and w = s.wix in
  for j = 0 to Array.length w.wvar - 1 do
    let p0 = w.wfirst.(2 * j)
    and p1 = w.wfirst.((2 * j) + 1)
    and p2 = w.wfirst.((2 * j) + 2) in
    set_kp s j (if p1 > p0 then t.kv.(w.wterm.(p1 - 1)) else min_int);
    set_kn s j (if p2 > p1 then t.kv.(w.wterm.(p1)) else max_int);
    if s.wdelta then wv_add s j else wbuf_add j j
  done;
  s.wcase <- 3;
  sync_elig s;
  touch_all s;
  if not s.wdelta then set_vars s (Array.sub !wbuf 0 (Array.length w.wvar))

(* ------------------------------------------------------------------------------------
   COUNTING PROPAGATION of a learned row (D-0346), BAGUETTE_PB_WAKE=count.

   The group watch above runs the row at every falsification of a WATCHED term, and when the
   row sits near its propagation point the watch must be most of the row: D-0344 section 7
   measured on hrc exp1-1-5145 482 runs of learned rows a conflict with the watched groups
   77 % of the row, on H_qr72_bag_def 717 runs with 54 of 76 groups, nearly all of them
   runs that choose again and prune nothing. RoundingSat's answer for such rows is COUNTING
   propagation (Elffers and Nordstrom, IJCAI 2018; Devriendt, CP 2020): keep the slack as
   terms are falsified, look at the row only when the slack falls below its largest
   coefficient. Here the counter is kept by the asks the engine already makes.

   THE COUNTER. Per cell [j] (a variable of the index [wix]) the row keeps the
   coefficients of its positive terms that were non-false when the cell was last COUNTED,
   and the same for its negative terms (with each run's cut, the four numbers of the cell
   side by side in [cc], D-0348, in one line with the cell's run bounds since D-0360, "THE
   LAYOUT" below); [cslack] is their sum over the cells minus the degree,
   and [cmx] at least each of them. A cell is counted from a domain by two
   binary searches in its runs of [wterm] and differences of [wcum]: its positive terms
   `x >= k` are non-false iff [k <= hi], a prefix of the run; its negative ones
   `x <= k - 1` iff [k > lo], a suffix. So a BOUND MOVE IS READ AS THE RUN OF RUNGS IT
   FALSIFIES: an upper bound that falls from [h] to [h'] falsifies the positive rungs of
   thresholds in (h', h] at once, the difference of [wcum] between the two cuts, and a lower
   bound that rises the negative rungs in (l, l'], whatever the number of rungs or of
   trail entries in between.

   THE KEYS. The cells' keys are the group watch's arrays, written by the count: [kp.(j)]
   the strongest non-false positive threshold counted (the largest [k <= hi]), [kn.(j)] the
   weakest non-false negative one (the smallest [k > lo]), [min_int] / [max_int] when there
   is none. So every non-false group is "required whole", the engine's key fails exactly
   when a move falsifies a term that was counted non-false, and a cell with nothing
   counted is not watched. On a failure the engine calls [wc_fail] ([count_fail]): the cell
   is counted again from the domain the engine read, [cslack] lowered by the difference,
   and the answer is [cslack < cmx]; when it is, [cmx] is first brought down to the
   largest count (one pass over the cells) and the test made again. A run of the row
   (the pass, as for every row) ends by counting every cell again ([count_resync]).

   WHY A DECLINE IS SOUND (I-P7). Let N_g be the non-false mass of a group now and C_g its
   count. (i) C_g <= N_g for every group, at every ask and at the end of every walk: a
   cell's count is taken from a domain of the trail; afterwards a pop only widens the
   domain, which can only add non-false terms (N_g grows), and a push that falsifies a
   counted term fails the cell's key, so the engine asks it (every entry is asked, in the
   walk after the run that pushed it or in the next call's seed when that call ended in a
   conflict, "THE INCREMENTAL SEED"), and the ask counts the cell again; a push that
   falsifies only terms above the counted cut leaves every counted term non-false. The
   row's own prunings are not asked (the self-wake veto), and [count_resync] at the end of
   its run counts every cell from the domains its prunings left. (ii) If [cslack >= cmx]
   then, for every group g, the true slack S = sum N - degree is at least
   [cslack] + (N_g - C_g) >= C_g + N_g - C_g = N_g, by (i) on the other groups and
   [cslack >= cmx >= C_g]; and N_g bounds every open term's ladder-effective coefficient in
   g ([effective] adds non-false terms of g only). So S >= 0 and S >= every open effective
   coefficient: [pass] finds no conflict and nothing forceable ([snapshot]'s note on
   [max_open]). (iii) Within a walk the answers are taken top-down, so a cell pushed below
   the entry asked may still carry its higher count (C_g > N_g for a moment); but every
   change to [cslack] or [cmx] is made by an ask that answers after it, and an ask only
   lowers [cslack], so if the counter ends the walk at [cslack < cmx] the last ask that
   lowered it said yes. A walk whose every answer is [false] therefore ends with (ii)'s
   premise true on counts that satisfy (i). (iv) The engine declines WITHOUT ASKING an
   entry that fails no key of the row, so no key may sit BELOW THE TRUTH when an entry is
   compared with it: every term non-false over the current domains is counted, and an
   entry that falsifies one fails its key. A count above the truth only makes its key fail
   sooner (an ask, which counts it again); a count below it is sound for an ask's answer
   ((i)) but not for this decline: its key sits under terms that are non-false, whose
   falsification no key fails, while the counter may say the row is near. The counts are
   taken from the current domains, the undo puts back exact ones (the tag rule of "THE
   UNDO", D-0357), and a stale row ("THE UNDO") is re-seeded by the newborn rule, its
   [cbase] being never above the fixpoint it was born at, or under the hybrid asks at every
   move until it counts again. Under BAGUETTE_DEBUG every decline is recorded and the
   declining row run by the engine ([check_declined]), and every resync checks the keys
   against the counts ([count_ok]).

   THE UNDO. RoundingSat adds a falsified literal's coefficient back when the literal is
   unassigned. (i) alone needs no undo (a pop only makes a count lower than the truth), but
   a count left low after a backjump runs the row where an exact counter would decline: the
   first version, without undo, found the counter low on 90 % of its runs on
   H_qr72_bag_def and 82 % on hrc (D-0346 section 3). So a count that replaces another is
   LOGGED (in one log for every row since D-0360, [gl], six ints and the row a record): the
   replaced count and key, TAGGED with the LAST
   TRAIL POSITION THE NEW COUNT READ, the trail length minus one at the ask (at the end of
   the run for the row's own prunings, [count_own]) (D-0357). A backtrack pops a suffix of
   the trail, so a record is undone exactly when an entry its count read is popped: when
   the trail falls to [L > tag] the new count read nothing that is gone and stands, exact;
   when [L <= tag] the replaced count comes back, newest first, so each cell gets the count
   in force before the first count that read a popped entry. That count read the trail
   below [L] only; it may be ABOVE the truth for an entry kept below [L] that a later,
   undone ask had counted, but such an entry lies in the range of a walk that also read the
   popped part, which is a SEED's (a run's walk lies within one level, and the search pops
   whole levels), and no fixpoint lies inside a seed's range, so the next call's seed starts
   at or below that walk's start and asks the entry again: the key fails on the count above
   the truth, and the ask counts the cell from the store. A seed spans levels after
   [Search.branch_assign], which opens two levels (`x >= m`, `x <= m`) for one call. Before
   D-0357 the tag was the walk's START: a backjump to the first of the two levels kept the
   seed's records, the counts stayed low with their keys under the terms the pop had made
   non-false again, and the next falsification of one was declined unasked ((iv); found on
   lot-sizing pigment15d under BAGUETTE_DEBUG). The undo is EAGER: [count_hook] runs at the start of every
   [Engine.propagate] ([Propagator.before_propagate]), before the seed asks anything, reads
   how far the trail fell ([Store.take_low_water] on a reader of its own) and undoes the
   records tagged at or above it, newest first, popping the one log (D-0360; per-row logs
   and buckets by tag before). It must be eager: a key restored after the engine has compared a
   new entry with the narrower key would miss that entry's falsification. The keys never
   unwatch a slot ([never_p], [never_n]: a key that cannot fail where nothing of the side
   is counted), so a restored key is asked from the next entry on. The search pops whole
   levels, and with the tag above the undo is exact whatever a walk spans. The counts of
   [count_resync] are not logged (a BASE record says where they were taken): a backtrack
   below [cbase] marks the row stale
   ([cstale]), and its next ask or run counts it again from the store first; so does a run
   the engine makes without asking ([wc_full]: the newborn rule re-seeds a row born after
   the fixpoint a backjump went back to without asking it, so entries of its cells may be
   uncounted). A record
   whose tag is below the first position of level 1 is not kept: what its count read is
   never popped. BAGUETTE_PB_WAKE_DIAG=1 prints the
   runs and how many [count_resync]s found the counter low.

   THE LAYOUT (D-0360). An ask reads one cell of one row among thousands, and D-0360 section
   1 measured where its time went on the qr72 bags: the first touch of a line of a row not
   asked since its last ask, in [count_cell] and in the undo, over the records [wix] and
   [wrow], the arrays [wfirst], [wcum], [kv] through [wterm], [cc] and the row's log. So
   everything the counter reads is in [cc] (but for a unit cell, and the numbers of the
   table, since D-0363): per cell one line of eight ints (the two cuts
   and counts the counter writes, then the run bounds [p0 p1 p2] and the variable, read
   only), and after the cells each position of [wterm]'s order as its threshold beside its
   cumulated coefficient, so a step over a run reads the thresholds and the difference of
   two cumulated sums in the same lines. A copy, written once ([count_layout]) from the
   index the group watch keeps; [count_ok] checks it under BAGUETTE_DEBUG. The undo is one
   log for every row, its tail always in the cache, instead of a log per row and buckets by
   tag ("THE UNDO STATE" below). Nothing the counter answers depends on where its numbers
   are: the same counts, keys, records and tags, hence the same asks answered the same
   way, the same search, the same proof (D-0360 section 3).

   THE UNIT CELLS AND THE UNIT ASK (D-0363). On the qr72 bags every cell is a Boolean, so a
   cell has one term and a step falsifies all of it; D-0363 section 1 measured the counting
   asks at three quarters of what `C'` costs there beyond the clause loop, with proof as
   without. So (i) a cell with exactly one term keeps its cut and count in its KEY, not in
   [cc] ([cu], "THE UNIT CELLS" at [unit_layout]): a step writes the key, the slack and a
   record and reads nothing of [cc]; (ii) a step that empties a run of several terms takes
   the count it replaces, without the positions; (iii) an undo record carries the key it
   replaces; (iv) every counting row's numbers an ask reads (the slack, [cmx], the epoch,
   whether it counts and is not stale, the degree) are in a DENSE TABLE by slot ([ctab],
   "THE COUNTING TABLE"), so that the engine asks a unit cell's entry from the table and the
   row's key array without the row's closure or record ([unit_decline], "THE UNIT ASK", and
   lib/core/engine.ml's section of that name), declining exactly what [count_fail] would
   decline. Every answer, count, key and record is the one of D-0360's layout: byte-identical
   (D-0363 section 3), the instructions within 1 % and the cycles of a conflict on qr72 def
   about four fifths of D-0360's.

   SAME DEDUCTIONS, OTHER ORDER. A run happens only when the counter allows a pruning, so
   fewer runs than the group watch, and the engine runs instances in another order: other
   trees and proofs than [keyed]. Under the switch only; the rows whose sums may overflow
   keep the whole watch ([choose_whole], [wcase = 3]).

   THE OPEN TEST (D-0353), BAGUETTE_PB_COUNT_OPEN=on, off by default. The test above runs
   the row when [cslack] falls below the largest count, and a count is the mass of a
   group's NON-FALSE terms, its TRUE ones included; a true term cannot be forced. D-0353
   measured 98.5 % of the counting rows' runs pruning nothing over its 40-instance sample
   at six times D-0350's budgets (costas-array 16: 2 239 runs a conflict, 99.6 % idle).
   Under the switch the row keeps an OPEN BOUND [cob], at least every side's C_g - T_g,
   with C_g its count and T_g the coefficients of its counted terms true over the current
   domain (a positive term `x >= k` is true iff [k <= lo], a negative one `x <= k - 1` iff
   [k > hi]). An ask that the test above would answer yes is declined when [cslack >= 0]
   and [cslack >= cob]; when [cob] does not settle it, [count_open_bound] takes it again
   (one pass over the counts, a binary search on each side whose count exceeds the bound so
   far, [cmx] brought down in the same pass) and the ask is a yes iff [cslack < cob].
   RoundingSat's counting loop skips the assigned terms the same way, among those whose
   coefficient exceeds the slack.
   Why a decline is sound: let S be the true slack and N_g the true non-false mass of g.
   By (i) on the groups other than g, S >= cslack - C_g + N_g. An open term of g has an
   effective coefficient at most the mass of g's non-false terms that are not true
   ([effective] adds non-false terms of g at least as strong as the term, and every one of
   them is open when the term is), so at most N_g - T*_g with T*_g the mass of ALL of g's
   true terms, and T*_g >= T_g. So C_g - T_g <= cslack gives S >= N_g - T_g >= every open
   effective coefficient of g, and cslack >= 0 gives S >= 0: [pass] finds no conflict and
   nothing forceable.
   Why [cob] stays a bound while the trail holds the prefix it was taken on ([cob_len],
   its last entry [cob_wit] still there, [cob_holds]): above that prefix a count only falls
   (an ask) or is restored by the undo to a value it had after that point, never above it,
   and domains only narrow, so T_g only grows; a resync, the one other way a count rises,
   drops [cob]. A count above the truth for a moment inside a walk (see (iii)) only makes
   [cob] larger. Each ask evaluates the test on the counts after its own count and the
   domains of the walk, which do not move during the walk; the last ask of a walk that
   changed a count therefore evaluated the walk's final counts, which satisfy (i), and a
   row no ask reached has nothing newly falsified, so it is where its last run or
   decline left it. Under BAGUETTE_DEBUG every decline is run by the engine
   ([check_declined]), as for the test above. Fewer runs, so another order and other
   trees: a switch.

   THE HYBRID (D-0353), BAGUETTE_PB_HYBRID=on under BAGUETTE_PB_WAKE=count, off by default.
   RoundingSat's hybrid (Devriendt, CP 2020): a row whose watch would be small is WATCHED,
   asked only when a watched term is falsified, like the clause's two watched literals; a
   row near propagation is COUNTED. D-0353 measured that a minimal watch would get about a
   third of the counting asks over its sample (18.5 % of those of the rows over 300 terms)
   and that the group watch on every row ([keyed]) costs more than counting because a
   failed watch is a RUN through the engine's queue. So here the watch is replaced INSIDE
   THE ASK, and a row moves between the two:
   - counting to watched: an ask the counting row DECLINES, when the counts say a watch of
     about half the counted groups or fewer exists ([far]: the counted mass at least twice
     the degree plus the largest count), turns it to the group watch's (a), chosen over the
     current domains ([to_watch]); its counting records are dropped ([cgen]);
   - a watched row's ask (a requirement failed): (a) is chosen again with that failure
     named ([hybrid_fail]), the other kept requirements taken as they were, and the ask
     declines when (a) holds; when (a) cannot be reached the row counts again from the
     store ([count_resync]) and answers as a counting row. Inside a walk a requirement
     falsified by an OLDER entry is not named yet, so a decline in the middle of a walk may
     have counted it; but the walk visits that entry before it ends, its key fails, and
     that ask drops it and chooses again (or counts): the row's last ask of the walk has
     every requirement that failed in the walk named, so the state the walk ends on is
     sound, and the engine runs the row if any ask said yes. (The debug check of [choose_a]
     that every unnamed requirement holds is therefore not made here; BAGUETTE_DEBUG's
     [check_declined] runs every declined row after the walk instead.) A run of a watched row that fails (a) counts after its pass
     instead of choosing (b).
   The ask changes the row's keys while the engine walks a slot: the engine brings the
   row's slots to them at the end of the walk or seed ([Propagator.keys_moved],
   lib/core/engine.ml "KEYS MOVED BY AN ASK"); a dropped key already reads [min_int] /
   [max_int] and an added one was chosen over the walk's domains, so nothing is missed.
   Why a decline is sound: a watched decline is the group watch's condition, a property of
   the current store, met by requirements all non-false now; after it, a requirement can
   only be falsified by a later entry, which its slot (synced before anything runs) asks,
   and a pop only widens it. A counting decline is the counting argument above, with one
   addition: a row that turned to counting at depth (a resync inside an ask) has counts no
   undo restores, and a pop below that point leaves uncounted terms non-false whose later
   falsification no cut would ask, while the counts may say the row is near. The newborn
   rule covers this for a row's first count, but not here; so under the hybrid a stale row
   (a pop below [cbase], [mark_stale]) has every key set to fail at every move of its side
   ([max_int] / [min_int]) until its next ask counts it again from the store. The random
   test of test/unit/test_pb.ml found that hole (a decline the bare row then pruned) before
   the stale keys, and passes with them on six seeds. Another order and other trees: a
   switch. *)

let ugen = ref 0
let count_asks = ref 0
let count_yes = ref 0
let count_runs = ref 0
let count_low = ref 0
let count_resyncs = ref 0
let count_undone = ref 0
let count_open_declined = ref 0
let count_unit_declined = ref 0
let hyb_to_watch = ref 0
let hyb_to_watch_failed = ref 0
let hyb_asks = ref 0
let hyb_to_count = ref 0
let hyb_run_to_count = ref 0

let () =
  if wake_diag then
    at_exit (fun () ->
        if !wake_mode = Wake_count then
          Printf.eprintf
            "diag: learned_pb_count asks=%d yes=%d runs=%d resyncs=%d low=%d undone=%d \
             gen=%d open_declined=%d hybrid: to_watch=%d failed=%d watched_asks=%d \
             to_count=%d run_to_count=%d unit_declined=%d\n\
             %!"
            !count_asks !count_yes !count_runs !count_resyncs !count_low !count_undone
            !ugen !count_open_declined !hyb_to_watch !hyb_to_watch_failed !hyb_asks
            !hyb_to_count !hyb_run_to_count !count_unit_declined)

(* A key that never fails, kept where a side has terms and none is counted non-false, so
   that the side's slot stays watched (the undo may restore a key there). [key_fails] tests
   [hi < kp] and [lo >= kn]; no domain reaches [min_int] or [max_int - 1] ([Checked]). *)
let never_p = min_int + 1
let never_n = max_int - 1

(* THE UNDO STATE (D-0360): one store at a time (a search has one), its own low-water reader,
   and ONE LOG FOR EVERY ROW, oldest first: [gl_row.(i)] the row of record [i] and
   [gl.(6 i .. 6 i + 5)] its TAG (the last trail position the count that replaced it read,
   D-0357; tags do not decrease along the log), the row's epoch ([cep]) when it was logged,
   the cell and side ([2 j] positive, [2 j + 1] negative, or [-1] for a BASE record), the
   count it replaced, the cut it replaced and the key that went with it (D-0363). A UNIT
   record (D-0363, a unit cell's step: [gl_push_unit]) has [-2 - (2 j + side)] for the cell
   and side and the row's SLOT for the cut; its [gl_row.(i)] is not written, and its undo
   reads the table and the slot's key array ([ckeys]) only. [count_resync] logs a BASE record at
   [cbase - 1]: popping it says that a backtrack went below the row's last count from the
   store, which marks the row stale. Beside the log, one MARK per distinct tag, the entry at
   that trail position when the tag was first logged ([gm_tag], [gm_wit]): a tag's records
   read a popped entry iff its position was popped since, i.e. the trail no longer reaches
   it or holds another entry there (each entry is a record of its own). The low water alone
   does not say it: it is the trail's smallest length since the previous call's hook, so every
   position the previous call pushed lies at or above it, popped or not; undoing every record
   at or above it (the first version of D-0360) undid the records of positions still on the
   trail and left their counts above the truth. A new store starts a new generation [ugen] and
   an empty log: a row of an older one is stale.

   Before D-0360 each row kept a log of its own and the hook found the rows to undo through
   BUCKETS by tag (the rows that logged at each tag), with a witness entry per bucket. One
   log and its marks replace both, with the same records undone in the same order for each
   row (newest first; the rows are independent of one another), and the same stale rule, so
   the counts, the keys and every answer are those of the per-row logs. The epoch is what
   keeps an older epoch's records out, as the per-row log's clearing did; the base record
   above them would mark the row stale anyway when they are popped, but with the epoch the
   counts of a stale row are the same as before D-0360 by construction, not by that
   argument. test/unit/test_pb.ml's [test_count_shared] drives three rows over one store
   and gives the same counters on the per-row logs and on this one; [test_count_lifetime]
   checks THE LIFETIME.

   THE LIFETIME of an evicted row (D-0350 section 4: a table of rows by index would keep
   every evicted row's state reachable). There is no table: a record holds its row by the
   pointer, every record is tagged above level 0 (a tag below the first position of level 1
   is not logged), so the first backtrack below its tag pops it and a restart pops them all.
   The popped slots are cleared when the log is EMPTY (a restart, or any backtrack to level
   0), all of them at once up to the high water [gl_hw], not one by one as they are popped:
   a clearing per record cost a write barrier per record. So an evicted row's state is
   reachable from the log while a record of it is on the log, or its popped slot is below
   the high water and not overwritten yet, until the next time the log is empty; undoing its
   records meanwhile writes into a row no one reads. The buckets of the per-row logs kept a
   row the same way until their tag was popped. *)
let u_owner : Store.t option ref = ref None
let u_reader = ref 0
let ub_dummy = lazy (watch_of (of_atoms []))
let gl_row : wstate array ref = ref [||]
let gl : int array ref = ref [||]
let gl_n = ref 0
let gl_hw = ref 0
let gm_tag : int array ref = ref [||]
let gm_wit : Store.entry array ref = ref [||]
let gm_n = ref 0

(* The first trail position of level 1 ([max_int] at level 0): a tag below it is never
   popped, so it is not logged. Read by [count_hook] once a call ([u_level1]): the level does
   not change within an [Engine.propagate] call. *)
let level1 store = if Store.level store > 0 then Store.trail_mark_at store 0 else max_int
let u_level1 = ref max_int

(* The ints of a record of [gl]: tag, epoch, cell and side, count, cut, key. *)
let gl_w = 6

(* Push a record of row [s]: [tag], the row's epoch, [cs], [m], [k] and [key], the key that
   went with [k] (D-0363: the undo puts it back without reading the positions); and the tag's
   mark if it is a new tag (the tags of the log do not decrease: a record is logged inside an
   [Engine.propagate] call, after the hook undid every record that read a popped entry, at
   the trail length minus one, at least that of every record left). *)
let gl_mark store tag =
  let g = !gm_n in
  if g = 0 || Array.unsafe_get !gm_tag (g - 1) <> tag then (
    if g >= Array.length !gm_tag then (
      let cap = Int.max 64 (2 * g) in
      let t = Array.make cap 0 and w = Array.make cap Store.dummy_entry in
      Array.blit !gm_tag 0 t 0 g;
      Array.blit !gm_wit 0 w 0 g;
      gm_tag := t;
      gm_wit := w);
    Array.unsafe_set !gm_tag g tag;
    Array.unsafe_set !gm_wit g (Store.trail_entry store tag);
    gm_n := g + 1)

let gl_room n =
  if n >= Array.length !gl_row then (
    let cap = Int.max 256 (2 * n) in
    let r = Array.make cap (Lazy.force ub_dummy) and g = Array.make (gl_w * cap) 0 in
    Array.blit !gl_row 0 r 0 n;
    Array.blit !gl 0 g 0 (gl_w * n);
    gl_row := r;
    gl := g)

let gl_push s store tag cs m k key =
  gl_mark store tag;
  let n = !gl_n in
  gl_room n;
  Array.unsafe_set !gl_row n s;
  let g = !gl and r = gl_w * n in
  Array.unsafe_set g r tag;
  Array.unsafe_set g (r + 1) (cep s);
  Array.unsafe_set g (r + 2) cs;
  Array.unsafe_set g (r + 3) m;
  Array.unsafe_set g (r + 4) k;
  Array.unsafe_set g (r + 5) key;
  gl_n := n + 1;
  if n >= !gl_hw then gl_hw := n + 1

(* A UNIT record (THE UNIT ASK, D-0363): side [cs] ([2 j] or [2 j + 1]) of a unit cell of the
   row at [slot] had count [m] (its coefficient) and key [key]; written [-2 - cs] in the
   cell's field and the slot in the cut's, the row nowhere: its undo reads the table and the
   slot's key array ([ckeys]) only, and the record is ints alone. The cell's variable [x] is
   in the cut's field above the slot (bits 32 and up), for the undo's write of the key copy
   (D-0383: the entry's slot in the engine is [3 x + 2] or [3 x + 1]). *)
let gl_push_unit store tag slot x cs m key =
  gl_mark store tag;
  let n = !gl_n in
  gl_room n;
  let g = !gl and r = gl_w * n in
  Array.unsafe_set g r tag;
  Array.unsafe_set g (r + 1) (Array.unsafe_get !ctab ((slot * cw) + 2));
  Array.unsafe_set g (r + 2) (-2 - cs);
  Array.unsafe_set g (r + 3) m;
  Array.unsafe_set g (r + 4) (slot lor (x lsl 32));
  Array.unsafe_set g (r + 5) key;
  gl_n := n + 1;
  if n >= !gl_hw then gl_hw := n + 1

(* The count of a unit cell's side (THE UNIT CELLS, D-0363) with coefficient [a] ([abs] of its [cu]) and key [k]:
   [a] while counted, 0 once its key is [never_p] / [never_n]. *)
let[@inline] ucount a k = if k = never_p || k = never_n then 0 else a

(* A backtrack went below [s]'s last count from the store: its counts may be low, so it
   counts again at its next use; under THE HYBRID (D-0353) every side with terms asks at
   every move until then. *)
(* PARTIAL COUNTING (D-0382): whether cell [j] is counted. A cell not counted has the keys no
   slot has on both its sides ([min_int] / [max_int]); a counted one has a threshold,
   [never_p] / [never_n] or a stale key on each side with terms, and every cell has a term. *)
let[@inline] counted s j =
  Array.unsafe_get s.kp j <> min_int || Array.unsafe_get s.kn j <> max_int

let mark_stale s =
  s.cstale <- true;
  sync_elig s;
  if !hybrid_on || !partial_on then
    let cc = s.cc and kp = s.kp and kn = s.kn and cu = s.cu in
    for j = 0 to (s.ctb / 8) - 1 do
      (* PARTIAL COUNTING: a cell not counted has no slot and stays so *)
      if (not !partial_on) || counted s j then (
        let b = 8 * j in
        (* a unit cell's cut and count, which its key no longer says, into [cc] for the
           debug check ([count_ok]); no answer reads a stale row's counts (THE UNIT CELLS) *)
        let u = Array.unsafe_get cu j in
        if u <> 0 then (
          let p0 = Array.unsafe_get cc (b + 4) and p2 = Array.unsafe_get cc (b + 6) in
          let np = if u > 0 then ucount u (Array.unsafe_get kp j) else 0
          and nn = if u < 0 then ucount (-u) (Array.unsafe_get kn j) else 0 in
          Array.unsafe_set cc b (if np > 0 then p0 + 1 else p0);
          Array.unsafe_set cc (b + 1) np;
          Array.unsafe_set cc (b + 2) (if nn > 0 then p2 - 1 else p2);
          Array.unsafe_set cc (b + 3) nn);
        if Array.unsafe_get cc (b + 5) > Array.unsafe_get cc (b + 4) then
          set_kp s j max_int;
        if Array.unsafe_get cc (b + 6) > Array.unsafe_get cc (b + 5) then
          set_kn s j min_int)
    done

(* The key a cut gives on side [cs land 1] of cell [cs lsr 1]: the threshold of the last
   counted positive term, or of the first counted negative one; [never_p] / [never_n] when
   nothing is counted. What [gl_undo] put back before D-0363, now the debug check of the key a
   record carries. *)
let key_of_cut s cs q =
  let cc = s.cc and tb = s.ctb and b = 8 * (cs lsr 1) in
  if cs land 1 = 0 then
    if q > Array.unsafe_get cc (b + 4) then Array.unsafe_get cc (tb + (2 * (q - 1)))
    else never_p
  else if q < Array.unsafe_get cc (b + 6) then Array.unsafe_get cc (tb + (2 * q))
  else never_n

let undo_key_ok s cs q key = s.cu.(cs lsr 1) = 0 && key_of_cut s cs q = key

(* Undo every record tagged at or above [l], newest first. A record is applied only while
   its row is of this store's generation and in the epoch it was logged in (an older
   epoch's records were dropped by a count from the store or a turn to a watch); a cell's
   count and cut come back, its key with them, the slack takes the difference and [cmx] the
   count. The slots are cleared when the log is empty (THE LIFETIME). *)
let gl_undo l =
  let g = !gl and rows = !gl_row in
  let n = ref !gl_n in
  while !n > 0 && Array.unsafe_get g (gl_w * (!n - 1)) >= l do
    let i = !n - 1 in
    let r = gl_w * i in
    let cs = Array.unsafe_get g (r + 2) in
    (if cs <= -2 then (
       (* a UNIT record (THE UNIT ASK): the table and the key array, not the row; applied
          while the slot's epoch is the record's, which no other row's epoch can be *)
       let sx = Array.unsafe_get g (r + 4) in
       let slot = sx land 0xFFFF_FFFF and tab = !ctab in
       let b = slot * cw in
       if Array.unsafe_get tab (b + 2) = Array.unsafe_get g (r + 1) then (
         let cs = -2 - cs in
         let j = cs lsr 1
         and m = Array.unsafe_get g (r + 3)
         and key = Array.unsafe_get g (r + 5)
         and keys = Array.unsafe_get !ckeys ((2 * slot) + (cs land 1)) in
         if Debug.enabled then
           Debug.check "D-0363: a unit record's key is a counted term's" (fun () ->
               m > 0 && key <> never_p && key <> never_n && key <> min_int
               && key <> max_int);
         Array.unsafe_set tab b
           (Array.unsafe_get tab b + m - ucount m (Array.unsafe_get keys j));
         Array.unsafe_set keys j key;
         (* the key copy (D-0383), through the slot's binding: no row here *)
         (let ep = Array.unsafe_get !cbpos slot in
          if Array.length ep > 0 then
            let up = 1 - (cs land 1) in
            let p = Array.unsafe_get ep ((2 * j) + up) in
            if p >= 0 then
              Array.unsafe_set
                (Array.unsafe_get (Array.unsafe_get !cbkc slot).Propagator.kc_v
                   ((3 * (sx lsr 32)) + 1 + up))
                p key);
         if m > Array.unsafe_get tab (b + 1) then Array.unsafe_set tab (b + 1) m;
         if len_diag then ld_addn !ld_slot_n.(slot) 18 1;
         incr count_undone))
     else
       let s = Array.unsafe_get rows i in
       if s.cgen = !ugen && cep s = Array.unsafe_get g (r + 1) then (
         if cs < 0 then mark_stale s
         else
           let m = Array.unsafe_get g (r + 3)
           and q = Array.unsafe_get g (r + 4)
           and key = Array.unsafe_get g (r + 5) in
           let j = cs lsr 1 in
           (* the key back from the record (D-0363), the one the cut [q] gives: checked *)
           if Debug.enabled then
             Debug.check "D-0363: an undo record's key is its cut's" (fun () ->
                 undo_key_ok s cs q key);
           let cc = s.cc and b = 8 * j in
           if cs land 1 = 0 then (
             set_cslack s (cslack s + m - Array.unsafe_get cc (b + 1));
             Array.unsafe_set cc b q;
             Array.unsafe_set cc (b + 1) m;
             set_kp s j key)
           else (
             set_cslack s (cslack s + m - Array.unsafe_get cc (b + 3));
             Array.unsafe_set cc (b + 2) q;
             Array.unsafe_set cc (b + 3) m;
             set_kn s j key);
           if m > cmx s then set_cmx s m;
           if len_diag then ld_addn s.wrow.n_terms 19 1;
           incr count_undone));
    n := i
  done;
  gl_n := !n;
  if !n = 0 then (
    Array.fill rows 0 !gl_hw (Lazy.force ub_dummy);
    gl_hw := 0)

(* Whether the position of mark [i] was popped since the mark was made. *)
let gm_gone store i =
  let b = Array.unsafe_get !gm_tag i in
  b >= Store.trail_length store || Store.trail_entry store b != Array.unsafe_get !gm_wit i

(* [Propagator.before_propagate] under BAGUETTE_PB_WAKE=count: undo what the backtracks
   since the last call popped (the header's "THE UNDO"). [Store.take_low_water] bounds the
   search from below: no position under it left the trail since the last call. Above it, a
   tag's records read a popped entry iff its mark is gone, and a gone mark has every mark
   above it gone too (a backtrack pops a suffix, and every record was logged before the
   pops this hook sees), so the marks are popped from the top while gone and the lowest
   gone tag [b0] is where the undo starts: a record tagged at or above [b0] read a popped
   entry, one tagged below it none. *)
let count_hook store =
  match !u_owner with
  | Some o when o == store ->
      u_level1 := level1 store;
      let l = Int.max 0 (Store.take_low_water store !u_reader) in
      let b0 = ref (-1) in
      while
        !gm_n > 0 && Array.unsafe_get !gm_tag (!gm_n - 1) >= l && gm_gone store (!gm_n - 1)
      do
        let i = !gm_n - 1 in
        b0 := Array.unsafe_get !gm_tag i;
        Array.unsafe_set !gm_wit i Store.dummy_entry;
        gm_n := i
      done;
      if !b0 >= 0 then gl_undo !b0
  | _ ->
      u_owner := Some store;
      u_reader := Store.register_low_water store;
      Array.fill !gl_row 0 !gl_hw (Lazy.force ub_dummy);
      gl_n := 0;
      gl_hw := 0;
      Array.fill !gm_wit 0 !gm_n Store.dummy_entry;
      gm_n := 0;
      u_level1 := level1 store;
      incr ugen

let () = if !wake_mode = Wake_count then Propagator.before_propagate := count_hook

(* Log that cell [j]'s side ([cs = 2 j + side], [side] 0 positive, 1 negative) had count
   [m] and cut [k], replaced by a count whose last trail position read is [tag]. *)
let[@inline] log_count s store ~tag cs m k key =
  if tag >= !u_level1 then gl_push s store tag cs m k key

(* THE LAYOUT (D-0360): [cc] for a counting row over the index [w], the line of each cell
   (its cuts and counts, written by the counts, then its run bounds and its variable) and,
   from [8 * cells] on, the threshold and the cumulated coefficient of each position of
   [wterm]'s order. Made from constants (D-0348). *)
let count_layout t w =
  let nv = Array.length w.wvar and nt = Array.length w.wterm in
  let tb = 8 * nv in
  let cc = Array.make (tb + (2 * (nt + 1))) 0 in
  for j = 0 to nv - 1 do
    let b = 8 * j in
    cc.(b + 4) <- w.wfirst.(2 * j);
    cc.(b + 5) <- w.wfirst.((2 * j) + 1);
    cc.(b + 6) <- w.wfirst.((2 * j) + 2);
    cc.(b + 7) <- w.wvar.(j)
  done;
  for p = 0 to nt do
    if p < nt then cc.(tb + (2 * p)) <- t.kv.(w.wterm.(p));
    cc.(tb + (2 * p) + 1) <- w.wcum.(p)
  done;
  cc

(* THE UNIT CELLS (D-0363): [cu] for a counting row over the index [w], from constants. A
   cell with exactly one term (every cell of a row over Boolean variables) has one side with
   that term and the other with none, so its cut has two values and its count two, the
   coefficient [a] or 0, and its key says which: the term's threshold while it is counted,
   [never_p] / [never_n] once it is not (and [min_int] / [max_int] on the empty side, as for
   every cell). So such a cell's cut and count are READ OFF ITS KEY ([ucount]) and not kept
   in [cc]: a step (its term falsified, the key failed) writes the key and the slack and
   logs, and reads nothing of [cc]; the undo writes the key back. Everything the counter
   answers is the same function of the same numbers, so the same answers (D-0363 section 3).
   The key is the count's witness only while the row counts and is not stale: a stale row
   under THE HYBRID has keys that fail at every move ([mark_stale]), and its counts are read
   by no answer, since it counts every cell again from the store before it answers or ends
   a run ([count_fail], [count_own]); the undo never reaches it ([gl_undo]: the base record
   that marks it stale is popped after its epoch's newer records, and the older ones are of
   an older epoch). *)
let unit_layout w =
  Array.init (Array.length w.wvar) (fun j ->
      let p0 = w.wfirst.(2 * j)
      and p1 = w.wfirst.((2 * j) + 1)
      and p2 = w.wfirst.((2 * j) + 2) in
      if p1 = p0 + 1 && p2 = p1 then w.wcum.(p1) - w.wcum.(p0)
      else if p1 = p0 && p2 = p1 + 1 then w.wcum.(p1) - w.wcum.(p2)
      else 0)

(* [cord] for a counting row over the index [w] (D-0366): every cell with its CAP, the largest
   count either of its sides can reach (the coefficients of that side's run), sorted by
   decreasing cap (by cell on a tie, so that the order is a function of the row). *)
let cap_order w =
  let nv = Array.length w.wvar in
  let c = w.wcum in
  let cap j =
    let p0 = w.wfirst.(2 * j)
    and p1 = w.wfirst.((2 * j) + 1)
    and p2 = w.wfirst.((2 * j) + 2) in
    Int.max (c.(p1) - c.(p0)) (c.(p2) - c.(p1))
  in
  let cells = Array.init nv (fun j -> (cap j, j)) in
  Array.sort
    (fun (a, i) (b, j) -> if a <> b then Int.compare b a else Int.compare i j)
    cells;
  let o = Array.make (2 * nv) 0 in
  Array.iteri
    (fun k (a, j) ->
      o.(2 * k) <- j;
      o.((2 * k) + 1) <- a)
    cells;
  o

(* [first_above] over [cc]'s positions: the first position of [a, b) whose threshold
   exceeds [c], [b] if none (the positions of a run are sorted by threshold). *)
let cfirst_above cc tb a b c =
  let lo = ref a and hi = ref b in
  while !lo < !hi do
    let mid = (!lo + !hi) lsr 1 in
    if Array.unsafe_get cc (tb + (2 * mid)) > c then hi := mid else lo := mid + 1
  done;
  !lo

(* ------------------------------------------------------------------------------------
   PARTIAL COUNTING (D-0382), BAGUETTE_PB_PARTIAL=on, off by default; THE HYBRID is off
   under it.

   WHY. A counting row is asked at every falsification of any of its terms, so a row of 100
   terms costs twice the asks of a row of 50 at every bound move, whatever its distance from
   propagation. THE HYBRID watches a far row instead, but its watched ask replaces the watch
   (a round of the row, then two slot moves in the engine after the walk), and a row near
   propagation turns back to counting with every cell recounted and every slot put back.
   D-0382 section 2 measured both under the cap of 100 terms: on the peacable queens the
   turns were 20 to 25 a conflict and most of the price; on H_qr72_bag_def the watched asks
   of the rows of 76 to 100 terms (835 a conflict) cost about five times a counting ask.

   THE RULE. A counting row is in one of two REGIMES, kept in the table beside its slack
   ([preg]).
   - EXACT: D-0346's row, every cell counted, every count logged and undone (THE UNDO), the
     counting test with the open test. A near row is exact.
   - PARTIAL: RoundingSat's watched propagation (Devriendt, CP 2020) on the counter. The row
     counts a PART of its cells, the others with count 0 and the keys no slot has
     ([min_int] / [max_int], [counted]): the engine holds no slot for them, so a bound move
     on one costs nothing. Nothing is logged and nothing is undone. The part is kept so that

       (J)   cslack  >=  every count          ([cmx] is at least every count)

     holds after every ask and every count from the store. An ask counts its cell again from
     the domain; a cell left with count 0 (every term false) leaves the part, and the engine
     removes its slot entry in place ([Propagator.partial_drop], lib/core/engine.ml): it
     never comes back by itself, as RoundingSat drops a falsified watch. When (J) fails, the
     part is EXTENDED inside the ask ([partial_extend]): cells not counted are counted from
     the store, round the cells from [pcur], until the slack reaches the TARGET, [cmx] plus
     the larger of [cmx] and BAGUETTE_PB_PARTIAL_MARGIN hundredths of the degree; a cell
     whose terms are all false is left out. When even (J) cannot be reached, every cell is
     counted from the store ([count_resync_all]) and the row is exact: the row is near. An exact row turns partial at an ask that leaves the slack at FAR or
     more ([pfar]: the target plus its margin again, set when the row becomes exact): a new
     epoch, which drops its records, and nothing else; its cells then leave the part as
     they are falsified.
   The unit ask ("THE UNIT ASK") answers a partial row's ask of a unit cell from the table
   (the cell leaves the part, declined iff (J) holds after), and the switch of an exact row
   too; every other case is [wc_fail]'s. A count from the store ([count_resync]: the first
   choice, a stale row) counts the part again, extends it to the target, drops counted
   cells while what stays is at the target plus the margin, and is exact (with its BASE
   record) when it counted every cell or (J) cannot be reached.

   WHY A DECLINE IS SOUND (I-P7). EXACT: D-0346's argument, (iv) included, since the row is
   exact only from a count of every cell from the store, and logs every count after it.
   PARTIAL: (i) of "COUNTING PROPAGATION", every count at most the truth: an ask or a count
   from the store reads the current domain, a cell not counted counts 0, and a pop only
   widens domains while no count moves. With (J), (ii) there says the pass finds no
   conflict and nothing to force, whatever the cells not counted or the stale counts do;
   (J) holds after every ask (a decline is answered only with it, a falling short extends
   or makes the row exact) and nothing else moves a count of a partial row: no undo, and a
   pop moves no count. So every decline of a partial row holds, its asks' and the engine's
   without an ask. The turn from exact to partial happens with (J) true (FAR is above the
   largest count) on exact counts; dropping the records leaves counts that a pop only
   leaves under the truth. A row the engine runs without asking is stale and counted from
   the store after its run, in either regime.

   SAME DEDUCTIONS, OTHER ORDER. A row runs only exact, when the counting test allows a
   pruning, so the rows run in another order than under THE HYBRID: other trees and proofs,
   a switch. Under BAGUETTE_DEBUG every decline is run by the engine ([check_declined]) and
   [count_ok] checks (J), the part and the counts. *)

(* PARTIAL COUNTING: cell [j] counted from the store as [count_resync] counts every cell: its
   cuts and counts into [cc] (a unit cell's into its keys, THE UNIT CELLS) and its keys set.
   Returns the sum of its two counts, their larger in [fresh_mx]. *)
let fresh_mx = ref 0

let count_fresh s store j =
  let cc = s.cc and tb = s.ctb in
  let b = 8 * j in
  let d = Store.get store (Var.of_int (Array.unsafe_get cc (b + 7))) in
  let p0 = Array.unsafe_get cc (b + 4)
  and p1 = Array.unsafe_get cc (b + 5)
  and p2 = Array.unsafe_get cc (b + 6) in
  let q = if p1 > p0 then cfirst_above cc tb p0 p1 d.Domain.hi else p0 in
  let r = if p2 > p1 then cfirst_above cc tb p1 p2 d.Domain.lo else p2 in
  let np = Array.unsafe_get cc (tb + (2 * q) + 1) - Array.unsafe_get cc (tb + (2 * p0) + 1)
  and nn =
    Array.unsafe_get cc (tb + (2 * p2) + 1) - Array.unsafe_get cc (tb + (2 * r) + 1)
  in
  if Array.unsafe_get s.cu j = 0 then (
    Array.unsafe_set cc b q;
    Array.unsafe_set cc (b + 1) np;
    Array.unsafe_set cc (b + 2) r;
    Array.unsafe_set cc (b + 3) nn);
  set_kp s j
    (if q > p0 then Array.unsafe_get cc (tb + (2 * (q - 1)))
     else if p1 > p0 then never_p
     else min_int);
  set_kn s j
    (if r < p2 then Array.unsafe_get cc (tb + (2 * r))
     else if p2 > p1 then never_n
     else max_int);
  fresh_mx := Int.max np nn;
  np + nn

(* PARTIAL COUNTING: the target of an extension over the largest count [mx]. *)
let[@inline] partial_target s mx = mx + Int.max mx (s.wrow.degree * !partial_margin / 100)

(* PARTIAL COUNTING: [count_resync] under BAGUETTE_PB_PARTIAL (the section above). Exact,
   with its BASE record, only when it counted every cell. *)
let count_resync_partial s store =
  let t = s.wrow in
  let nv = s.ctb / 8 in
  let first = s.wcase <> 4 in
  let sum = ref 0 and mx = ref 0 and out = ref 0 in
  (* the cells counted before, counted again *)
  for j = 0 to nv - 1 do
    if (not first) && counted s j then (
      sum := !sum + count_fresh s store j;
      if !fresh_mx > !mx then mx := !fresh_mx)
    else incr out
  done;
  (* extended round the cells to the target *)
  let j = ref s.pcur and n = ref 0 in
  while !out > 0 && !sum - t.degree < partial_target s !mx && !n < nv do
    let jj = !j in
    (if first || not (counted s jj) then
       let c = count_fresh s store jj in
       if c = 0 then (
         (* all its terms false: it adds nothing, left out *)
         set_kp s jj min_int;
         set_kn s jj max_int)
       else (
         sum := !sum + c;
         if !fresh_mx > !mx then mx := !fresh_mx;
         decr out;
         if not first then touch s jj));
    incr n;
    j := if jj + 1 = nv then 0 else jj + 1
  done;
  s.pcur <- !j;
  (* short of the target with every cell that has a count: every cell counted, exact *)
  let exact = !out = 0 || !sum - t.degree < !mx in
  if exact && !out > 0 then (
    for jj = 0 to nv - 1 do
      if not (counted s jj) then (
        sum := !sum + count_fresh s store jj;
        if !fresh_mx > !mx then mx := !fresh_mx;
        if not first then touch s jj)
    done;
    out := 0);
  (* a partial part far above the target drops counted cells (counts above 0) while what
     stays is at the target plus the margin again *)
  let keep = partial_target s !mx + (partial_target s !mx - !mx) in
  if (not exact) && !sum - t.degree > keep then
    for jj = 0 to nv - 1 do
      if counted s jj then
        let u = Array.unsafe_get s.cu jj in
        let c =
          if u > 0 then
            let k = Array.unsafe_get s.kp jj in
            if k = never_p then 0 else u
          else if u < 0 then
            let k = Array.unsafe_get s.kn jj in
            if k = never_n then 0 else -u
          else Array.unsafe_get s.cc ((8 * jj) + 1) + Array.unsafe_get s.cc ((8 * jj) + 3)
        in
        if c > 0 && !sum - c - t.degree >= keep then (
          Array.unsafe_set s.cc (8 * jj) (Array.unsafe_get s.cc ((8 * jj) + 4));
          Array.unsafe_set s.cc ((8 * jj) + 1) 0;
          Array.unsafe_set s.cc ((8 * jj) + 2) (Array.unsafe_get s.cc ((8 * jj) + 6));
          Array.unsafe_set s.cc ((8 * jj) + 3) 0;
          set_kp s jj min_int;
          set_kn s jj max_int;
          touch s jj;
          sum := !sum - c;
          incr out)
    done;
  if first then (
    (* the cells left out by the first count: their cuts the empty ends, counts 0 *)
    for jj = 0 to nv - 1 do
      if not (counted s jj) then (
        let b = 8 * jj in
        Array.unsafe_set s.cc b (Array.unsafe_get s.cc (b + 4));
        Array.unsafe_set s.cc (b + 1) 0;
        Array.unsafe_set s.cc (b + 2) (Array.unsafe_get s.cc (b + 6));
        Array.unsafe_set s.cc (b + 3) 0)
    done;
    touch_all s);
  let cs = !sum - t.degree in
  incr count_resyncs;
  if s.wcase = 4 && cs > cslack s then incr count_low;
  set_cslack s cs;
  set_cmx s !mx;
  s.cob_len <- -1;
  new_epoch s;
  s.cstale <- false;
  s.cgen <- !ugen;
  set_ppout s !out;
  set_preg s (if exact then 0 else 1);
  set_pfar s keep;
  let b = Store.trail_length store in
  s.cbase <- b;
  if exact && b - 1 >= level1 store then gl_push s store (b - 1) (-1) 0 0 0;
  s.wcase <- 4;
  sync_elig s

(* Every cell counted from the store, the keys with them ([never_p], [never_n] where a side
   has terms and nothing counted), [cslack] and [cmx] exact for those counts; a new epoch
   (the older records dropped), the base set here and its BASE record logged. The first
   choice, and a stale row's next use. Under PARTIAL COUNTING, [count_resync_partial]. *)
let count_resync_all s store =
  let t = s.wrow and cc = s.cc and tb = s.ctb in
  let nv = tb / 8 in
  let sum = ref 0 and mx = ref 0 in
  for j = 0 to nv - 1 do
    let b = 8 * j in
    let d = Store.get store (Var.of_int (Array.unsafe_get cc (b + 7))) in
    let p0 = Array.unsafe_get cc (b + 4)
    and p1 = Array.unsafe_get cc (b + 5)
    and p2 = Array.unsafe_get cc (b + 6) in
    let q = if p1 > p0 then cfirst_above cc tb p0 p1 d.Domain.hi else p0 in
    let r = if p2 > p1 then cfirst_above cc tb p1 p2 d.Domain.lo else p2 in
    let np =
      Array.unsafe_get cc (tb + (2 * q) + 1) - Array.unsafe_get cc (tb + (2 * p0) + 1)
    and nn =
      Array.unsafe_get cc (tb + (2 * p2) + 1) - Array.unsafe_get cc (tb + (2 * r) + 1)
    in
    (* a unit cell's cut and count are its key's (THE UNIT CELLS, D-0363) *)
    if Array.unsafe_get s.cu j = 0 then (
      Array.unsafe_set cc b q;
      Array.unsafe_set cc (b + 1) np;
      Array.unsafe_set cc (b + 2) r;
      Array.unsafe_set cc (b + 3) nn);
    sum := !sum + np + nn;
    if np > !mx then mx := np;
    if nn > !mx then mx := nn;
    let kp =
      if q > p0 then Array.unsafe_get cc (tb + (2 * (q - 1)))
      else if p1 > p0 then never_p
      else min_int
    and kn =
      if r < p2 then Array.unsafe_get cc (tb + (2 * r))
      else if p2 > p1 then never_n
      else max_int
    in
    if kp <> Array.unsafe_get s.kp j then set_kp s j kp;
    if kn <> Array.unsafe_get s.kn j then set_kn s j kn
  done;
  (* Every cell has a term, so after a count every cell has a key ([never_p] / [never_n]
     where nothing is counted), and no undo restores [min_int] or [max_int]: the set is
     every cell from the first count on, which the engine takes at once (D-0348). *)
  if s.wcase <> 4 then touch_all s;
  let cs = !sum - t.degree in
  incr count_resyncs;
  if s.wcase = 4 && cs > cslack s then incr count_low;
  set_cslack s cs;
  set_cmx s !mx;
  s.cob_len <- -1;
  new_epoch s;
  s.cstale <- false;
  s.cgen <- !ugen;
  let b = Store.trail_length store in
  s.cbase <- b;
  if b - 1 >= level1 store then gl_push s store (b - 1) (-1) 0 0 0;
  if !partial_on then (
    (* PARTIAL COUNTING (D-0382): exact, every cell counted *)
    set_preg s 0;
    set_ppout s 0;
    set_pfar s (partial_target s !mx + (partial_target s !mx - !mx)));
  s.wcase <- 4;
  sync_elig s

let count_resync s store =
  if len_diag then ld_addn s.wrow.n_terms 20 1;
  if !partial_on then count_resync_partial s store else count_resync_all s store

(* [cmx] brought down to the largest count. *)
(* The counts of cell [j]: [cc]'s, or a unit cell's key's (THE UNIT CELLS, D-0363). *)
(* A unit cell's key [min_int] (positive) / [max_int] (negative) is a cell PARTIAL COUNTING
   does not count (D-0382): count 0. No other row's unit cell has it (a stale key is the
   other one of the two). *)
let[@inline] count_pos s j =
  let u = Array.unsafe_get s.cu j in
  if u > 0 then
    let k = Array.unsafe_get s.kp j in
    if k = min_int then 0 else ucount u k
  else if u < 0 then 0
  else Array.unsafe_get s.cc ((8 * j) + 1)

let[@inline] count_neg s j =
  let u = Array.unsafe_get s.cu j in
  if u < 0 then
    let k = Array.unsafe_get s.kn j in
    if k = max_int then 0 else ucount (-u) k
  else if u > 0 then 0
  else Array.unsafe_get s.cc ((8 * j) + 3)

let count_max s =
  let mx = ref 0 in
  for j = 0 to (s.ctb / 8) - 1 do
    let a = count_pos s j and b = count_neg s j in
    if a > !mx then mx := a;
    if b > !mx then mx := b
  done;
  set_cmx s !mx

(* [count_cell] on a cell of several terms: a count only falls here, since a key fails only
   below the counted cut, so the new cut is below the old one, found by stepping down from it
   (a bound move falsifies one or a few rungs as a rule), by a binary search after eight
   steps. Everything read is the cell's line of [cc] and its positions (THE LAYOUT, D-0360);
   a step that empties the counted run takes its whole count, without the positions
   (D-0363). *)
let count_cell_runs s store ~tag j (d : Domain.t) =
  let cc = s.cc and tb = s.ctb and b = 8 * j in
  let hi = d.Domain.hi in
  let kp = s.kp in
  if hi < Array.unsafe_get kp j then (
    let p0 = Array.unsafe_get cc (b + 4) and q0 = Array.unsafe_get cc b in
    (* [q0 - 1] is the term of the failed key: false *)
    let q = ref (q0 - 1) and n = ref 0 in
    while !n < 8 && !q > p0 && Array.unsafe_get cc (tb + (2 * (!q - 1))) > hi do
      decr q;
      incr n
    done;
    if !n = 8 && !q > p0 && Array.unsafe_get cc (tb + (2 * (!q - 1))) > hi then
      q := cfirst_above cc tb p0 !q hi;
    let q = !q in
    let old = Array.unsafe_get cc (b + 1) in
    log_count s store ~tag (2 * j) old q0 (Array.unsafe_get kp j);
    (* a step that empties the counted prefix [p0, q0) takes all of [old] (D-0363) *)
    let delta =
      if q = p0 then old
      else Array.unsafe_get cc (tb + (2 * q0) + 1) - Array.unsafe_get cc (tb + (2 * q) + 1)
    in
    set_cslack s (cslack s - delta);
    Array.unsafe_set cc (b + 1) (old - delta);
    Array.unsafe_set cc b q;
    set_kp s j (if q > p0 then Array.unsafe_get cc (tb + (2 * (q - 1))) else never_p));
  let lo = d.Domain.lo in
  let kn = s.kn in
  if lo >= Array.unsafe_get kn j then (
    let p2 = Array.unsafe_get cc (b + 6) and r0 = Array.unsafe_get cc (b + 2) in
    (* [r0] is the term of the failed key: false *)
    let r = ref (r0 + 1) and n = ref 0 in
    while !n < 8 && !r < p2 && Array.unsafe_get cc (tb + (2 * !r)) <= lo do
      incr r;
      incr n
    done;
    if !n = 8 && !r < p2 && Array.unsafe_get cc (tb + (2 * !r)) <= lo then
      r := cfirst_above cc tb !r p2 lo;
    let r = !r in
    let old = Array.unsafe_get cc (b + 3) in
    log_count s store ~tag ((2 * j) + 1) old r0 (Array.unsafe_get kn j);
    (* a step that empties the counted suffix [r0, p2) takes all of [old] (D-0363) *)
    let delta =
      if r = p2 then old
      else Array.unsafe_get cc (tb + (2 * r) + 1) - Array.unsafe_get cc (tb + (2 * r0) + 1)
    in
    set_cslack s (cslack s - delta);
    Array.unsafe_set cc (b + 3) (old - delta);
    Array.unsafe_set cc (b + 2) r;
    set_kn s j (if r < p2 then Array.unsafe_get cc (tb + (2 * r)) else never_n))

(* Count again the side(s) of cell [j] whose key fails over [d], logging what they replace
   under [tag], the last trail position [d] reflects. A unit cell reads its key and nothing
   of [cc] (THE UNIT CELLS, D-0363); any other cell its runs. *)
let count_cell s store ~tag j (d : Domain.t) =
  let u = Array.unsafe_get s.cu j in
  if u > 0 then (
    (* a unit cell (THE UNIT CELLS, D-0363): its one positive term, counted while its key
       is its threshold, is false: the count [u] goes, the key becomes [never_p] *)
    let kp = s.kp in
    let k = Array.unsafe_get kp j in
    if d.Domain.hi < k then (
      if tag >= !u_level1 then
        gl_push_unit store tag s.cslot (Array.unsafe_get s.wix.wvar j) (2 * j) u k;
      set_cslack s (cslack s - u);
      set_kp s j never_p))
  else if u < 0 then (
    let kn = s.kn in
    let k = Array.unsafe_get kn j in
    if d.Domain.lo >= k then (
      if tag >= !u_level1 then
        gl_push_unit store tag s.cslot
          (Array.unsafe_get s.wix.wvar j)
          ((2 * j) + 1)
          (-u) k;
      set_cslack s (cslack s + u);
      set_kn s j never_n))
  else count_cell_runs s store ~tag j d

(* ------------------------------------------------------------------------------------
   THE COUNTING DIAGNOSIS (D-0353), BAGUETTE_PB_COUNT_DIAG=1. It decides nothing: it reads
   the rows' counts and the store and prints, every BAGUETTE_PB_COUNT_DIAG_EVERY conflicts
   (1 000 by default, the clock [cdiag_clock] that lib/core/search.ml sets), where the
   learned rows' asks go and how far the rows alive sit from propagation.

   THE MINIMAL WATCH of a row over amounts A (one per non-empty group, a group the
   (variable, polarity) run of its rungs, its amount the non-false part's coefficients):
   the group watch's condition (the section "WATCHED PROPAGATION") with the largest groups
   first, the fewest groups [k] with  sum of the k largest  -  the largest  >=  degree
   (Devriendt, CP 2020: watched coefficients at least the degree plus the largest one).
   When no [k] exists the row is NEAR: no watch over non-false terms, the group watch's
   (b). Measured at a sample of the asks (one in [cdiag_sample]) from the counts before
   the ask, and for every row alive at a dump from the store. An ask HITS the watch when
   its group is among the [k] (ties counted in) or the row is near: a watch would have been
   asked too. *)
let cdiag = Sys.getenv_opt "BAGUETTE_PB_COUNT_DIAG" = Some "1"

let cdiag_every =
  match Option.bind (Sys.getenv_opt "BAGUETTE_PB_COUNT_DIAG_EVERY") int_of_string_opt with
  | Some n when n > 0 -> n
  | _ -> 1000

let cdiag_sample =
  match
    Option.bind (Sys.getenv_opt "BAGUETTE_PB_COUNT_DIAG_SAMPLE") int_of_string_opt
  with
  | Some n when n > 0 -> n
  | _ -> 64

let cdiag_lbd = ref 0
let cdiag_clock = ref 0

type drow = { d_s : wstate; d_id : int; d_lbd : int; d_birth : int; mutable d_asks : int }

let cd_rows : drow array ref = ref [||]
let cd_n = ref 0

(* Buckets: size (terms) <= 10, 30, 100, 300, more; LBD <= 2, 6, 15, 40, more; age
   (conflicts since the row was learned) < 1 000, 5 000, 20 000, 50 000, more. *)
let bk_size n =
  if n <= 10 then 0
  else if n <= 30 then 1
  else if n <= 100 then 2
  else if n <= 300 then 3
  else 4

let bk_lbd l =
  if l <= 2 then 0
  else if l <= 6 then 1
  else if l <= 15 then 2
  else if l <= 40 then 3
  else 4

let bk_age a =
  if a < 1000 then 0
  else if a < 5000 then 1
  else if a < 20000 then 2
  else if a < 50000 then 3
  else 4

(* The window's ask-weighted numbers, [dim * 5 + bucket], dim 0 size, 1 LBD, 2 age:
   asks, sampled asks, the sampled asks' summed watch share of the non-false groups and of
   the row's groups (in thousandths), near, hits. *)
let w_asks = Array.make 15 0
let w_samp = Array.make 15 0
let w_sh = Array.make 15 0
let w_shr = Array.make 15 0
let w_near = Array.make 15 0
let w_hit = Array.make 15 0
let w_yes = ref 0
let w_runs = ref 0
let w_idle = ref 0
let w_wasks = ref 0
let w_wruns = ref 0
let w_widle = ref 0
let w_all = ref 0
let cd_buf = ref (Array.make 64 0)

let cdiag_register s ~id =
  if cdiag then (
    if !cd_n >= Array.length !cd_rows then (
      let a =
        Array.make
          (Int.max 64 (2 * !cd_n))
          { d_s = s; d_id = -1; d_lbd = 0; d_birth = 0; d_asks = 0 }
      in
      Array.blit !cd_rows 0 a 0 !cd_n;
      cd_rows := a);
    !cd_rows.(!cd_n) <-
      { d_s = s; d_id = id; d_lbd = !cdiag_lbd; d_birth = !cdiag_clock; d_asks = 0 };
    s.wdg <- !cd_n;
    incr cd_n)

(* The minimal watch over the first [m] amounts of [cd_buf]: (k, non-empty groups), k = -1
   when near. *)
let min_watch m degree =
  let a = Array.sub !cd_buf 0 m in
  Array.sort (fun x y -> Int.compare y x) a;
  let g = ref 0 in
  Array.iter (fun x -> if x > 0 then incr g) a;
  let k = ref (-1) and sum = ref 0 and i = ref 1 in
  while !k < 0 && !i < m && a.(!i) > 0 do
    sum := !sum + a.(!i);
    if !sum >= degree then k := !i + 1;
    incr i
  done;
  if degree <= 0 then k := 1;
  let kth = if !k > 0 then a.(!k - 1) else 0 in
  (!k, !g, kth)

let cd_put m x =
  if m >= Array.length !cd_buf then (
    let b = Array.make ((2 * m) + 2) 0 in
    Array.blit !cd_buf 0 b 0 m;
    cd_buf := b);
  !cd_buf.(m) <- x

(* At an ask of a counting row on cell [j], BEFORE the cell is counted again. *)
let cdiag_ask s store j (d : Domain.t) =
  if s.wdg >= 0 then (
    let r = !cd_rows.(s.wdg) in
    r.d_asks <- r.d_asks + 1;
    let t = s.wrow in
    let b0 = bk_size t.n_terms
    and b1 = 5 + bk_lbd r.d_lbd
    and b2 = 10 + bk_age (!cdiag_clock - r.d_birth) in
    List.iter (fun b -> w_asks.(b) <- w_asks.(b) + 1) [ b0; b1; b2 ];
    incr w_all;
    if !w_all mod cdiag_sample = 0 && not (s.cstale || s.cgen <> !ugen) then (
      let w = s.wix in
      let nv = Array.length w.wvar in
      let gr = ref 0 in
      for c = 0 to nv - 1 do
        cd_put (2 * c) (count_pos s c);
        cd_put ((2 * c) + 1) (count_neg s c);
        if w.wfirst.((2 * c) + 1) > w.wfirst.(2 * c) then incr gr;
        if w.wfirst.((2 * c) + 2) > w.wfirst.((2 * c) + 1) then incr gr
      done;
      let k, g, kth = min_watch (2 * nv) t.degree in
      (* the asked group: the side(s) whose key fails over [d] *)
      let ap = if d.Domain.hi < s.kp.(j) then count_pos s j else 0
      and an = if d.Domain.lo >= s.kn.(j) then count_neg s j else 0 in
      let hit = k < 0 || (ap > 0 && ap >= kth) || (an > 0 && an >= kth) in
      List.iter
        (fun b ->
          w_samp.(b) <- w_samp.(b) + 1;
          if k < 0 then w_near.(b) <- w_near.(b) + 1
          else (
            w_sh.(b) <- w_sh.(b) + (1000 * k / Int.max 1 g);
            w_shr.(b) <- w_shr.(b) + (1000 * k / Int.max 1 !gr));
          if hit then w_hit.(b) <- w_hit.(b) + 1)
        [ b0; b1; b2 ];
      ignore store))

(* A dump: the window's asks and runs, then every row alive ([live] the engine's answer by
   instance id) measured from the store; the dead rows leave the registry. *)
let cdiag_dump store ~live =
  let clk = !cdiag_clock in
  Printf.eprintf
    "cdiag-win clock=%d asks=%d yes=%d runs=%d idle=%d wasks=%d wruns=%d widle=%d\n" clk
    !w_all !w_yes !w_runs !w_idle !w_wasks !w_wruns !w_widle;
  let dims = [| "size"; "lbd"; "age" |] in
  for b = 0 to 14 do
    if w_asks.(b) > 0 then
      Printf.eprintf
        "cdiag-wbk clock=%d dim=%s b=%d asks=%d samp=%d near=%d hit=%d sh=%d shr=%d\n" clk
        dims.(b / 5)
        (b mod 5) w_asks.(b) w_samp.(b) w_near.(b) w_hit.(b)
        (if w_samp.(b) > w_near.(b) then w_sh.(b) / (w_samp.(b) - w_near.(b)) else 0)
        (if w_samp.(b) > w_near.(b) then w_shr.(b) / (w_samp.(b) - w_near.(b)) else 0)
  done;
  List.iter (fun a -> Array.fill a 0 15 0) [ w_asks; w_samp; w_sh; w_shr; w_near; w_hit ];
  List.iter (fun r -> r := 0) [ w_all; w_yes; w_runs; w_idle; w_wasks; w_wruns; w_widle ];
  (* rows alive *)
  let rows = Array.make 15 0
  and terms = Array.make 15 0
  and nft = Array.make 15 0
  and sh = Array.make 15 0
  and near = Array.make 15 0
  and asks = Array.make 15 0
  and built = Array.make 15 0 in
  let alive = ref 0 and tt = ref 0 and tnf = ref 0 and unbuilt = ref 0 and keep = ref 0 in
  for i = 0 to !cd_n - 1 do
    let r = !cd_rows.(i) in
    if live r.d_id then (
      !cd_rows.(!keep) <- r;
      r.d_s.wdg <- !keep;
      incr keep;
      incr alive;
      let s = r.d_s in
      let t = s.wrow in
      tt := !tt + t.n_terms;
      let bs = [ bk_size t.n_terms; 5 + bk_lbd r.d_lbd; 10 + bk_age (clk - r.d_birth) ] in
      List.iter
        (fun b ->
          rows.(b) <- rows.(b) + 1;
          terms.(b) <- terms.(b) + t.n_terms;
          asks.(b) <- asks.(b) + r.d_asks)
        bs;
      r.d_asks <- 0;
      if s.wcase = 0 || Array.length s.wix.wvar = 0 then incr unbuilt
      else
        let w = s.wix and c = s.wix.wcum in
        let nv = Array.length w.wvar in
        let nf = ref 0 in
        for j = 0 to nv - 1 do
          let d = Store.get store (Var.of_int w.wvar.(j)) in
          let p0 = w.wfirst.(2 * j)
          and p1 = w.wfirst.((2 * j) + 1)
          and p2 = w.wfirst.((2 * j) + 2) in
          let q = first_above t w p0 p1 d.Domain.hi
          and rr = first_above t w p1 p2 d.Domain.lo in
          cd_put (2 * j) (c.(q) - c.(p0));
          cd_put ((2 * j) + 1) (c.(p2) - c.(rr));
          nf := !nf + (q - p0) + (p2 - rr)
        done;
        let k, g, _ = min_watch (2 * nv) t.degree in
        tnf := !tnf + !nf;
        List.iter
          (fun b ->
            built.(b) <- built.(b) + 1;
            nft.(b) <- nft.(b) + !nf;
            if k < 0 then near.(b) <- near.(b) + 1
            else sh.(b) <- sh.(b) + (1000 * k / Int.max 1 g))
          bs)
    else r.d_s.wdg <- -1
  done;
  cd_n := !keep;
  Printf.eprintf "cdiag-alive clock=%d rows=%d terms=%d nonfalse=%d unbuilt=%d level=%d\n"
    clk !alive !tt !tnf !unbuilt (Store.level store);
  for b = 0 to 14 do
    if rows.(b) > 0 then
      Printf.eprintf
        "cdiag-abk clock=%d dim=%s b=%d rows=%d terms=%d nonfalse=%d built=%d near=%d \
         sh=%d asks=%d\n"
        clk
        dims.(b / 5)
        (b mod 5) rows.(b) terms.(b) nft.(b) built.(b) near.(b)
        (if built.(b) > near.(b) then sh.(b) / (built.(b) - near.(b)) else 0)
        asks.(b)
  done;
  flush stderr

(* THE OPEN TEST (the section above): the open bound taken again, every side's counted
   coefficients minus those of its counted terms true over the current domain, a side
   whose count does not exceed the bound so far passed without reading its domain; [cmx]
   brought down to the largest count in the same pass.

   The cells are visited in decreasing CAP ([cord], D-0366), and the pass stops at the first
   cell whose cap does not exceed the bound so far: every cell after it has a count, hence
   an open part, at most its cap, so at most the bound, which is at most the largest count
   met (an open part never exceeds its count). Both results are maxima, which do not depend
   on the order, so [cob] and [cmx] are those of the whole pass, and so is every answer; the
   domains read are fewer, and nothing else is written. *)
(* The open bound and the largest count by the whole pass in index order, as before D-0366:
   the debug check of [count_open_bound]'s early stop. *)
let open_bound_full s store =
  let cc = s.cc and tb = s.ctb and cu = s.cu in
  let nv = tb / 8 in
  let b = ref 0 and mx = ref 0 in
  for jj = 0 to nv - 1 do
    let u = Array.unsafe_get cu jj in
    if u <> 0 then (
      (* a unit cell (THE UNIT CELLS, D-0363): its key, its variable from the index; the
         counted term is true iff [k <= lo] (positive) or [k > hi] (negative) *)
      let k = Array.unsafe_get (if u > 0 then s.kp else s.kn) jj in
      let n = ucount (if u > 0 then u else -u) k in
      if n > !mx then mx := n;
      if n > !b then
        let d = Store.get store (Var.of_int (Array.unsafe_get s.wix.wvar jj)) in
        if not (if u > 0 then k <= d.Domain.lo else k > d.Domain.hi) then b := n)
    else
      let l = 8 * jj in
      let np = Array.unsafe_get cc (l + 1) and nn = Array.unsafe_get cc (l + 3) in
      if np > !mx then mx := np;
      if nn > !mx then mx := nn;
      if np > !b || nn > !b then (
        let d = Store.get store (Var.of_int (Array.unsafe_get cc (l + 7))) in
        (if np > !b then
           (* the counted positive terms [p0, q); true iff k <= lo *)
           let p0 = Array.unsafe_get cc (l + 4) and q = Array.unsafe_get cc l in
           let tq = cfirst_above cc tb p0 q d.Domain.lo in
           let o =
             np
             - (Array.unsafe_get cc (tb + (2 * tq) + 1)
               - Array.unsafe_get cc (tb + (2 * p0) + 1))
           in
           if o > !b then b := o);
        if nn > !b then
          (* the counted negative terms [r, p2); true iff k > hi *)
          let r = Array.unsafe_get cc (l + 2) and p2 = Array.unsafe_get cc (l + 6) in
          let tr = cfirst_above cc tb r p2 d.Domain.hi in
          let o =
            nn
            - (Array.unsafe_get cc (tb + (2 * p2) + 1)
              - Array.unsafe_get cc (tb + (2 * tr) + 1))
          in
          if o > !b then b := o)
  done;
  (!mx, !b)

let count_open_bound s store =
  if len_diag then ld_addn s.wrow.n_terms 17 1;
  let cc = s.cc and tb = s.ctb and cu = s.cu and ord = s.cord in
  let nv = tb / 8 in
  let b = ref 0 and mx = ref 0 and k = ref 0 in
  while !k < nv && Array.unsafe_get ord ((2 * !k) + 1) > !b do
    let jj = Array.unsafe_get ord (2 * !k) in
    incr k;
    let u = Array.unsafe_get cu jj in
    if u <> 0 then (
      (* a unit cell (THE UNIT CELLS, D-0363): its key, its variable from the index; the
         counted term is true iff [k <= lo] (positive) or [k > hi] (negative) *)
      let k = Array.unsafe_get (if u > 0 then s.kp else s.kn) jj in
      let n = ucount (if u > 0 then u else -u) k in
      if n > !mx then mx := n;
      if n > !b then
        let d = Store.get store (Var.of_int (Array.unsafe_get s.wix.wvar jj)) in
        if not (if u > 0 then k <= d.Domain.lo else k > d.Domain.hi) then b := n)
    else
      let l = 8 * jj in
      let np = Array.unsafe_get cc (l + 1) and nn = Array.unsafe_get cc (l + 3) in
      if np > !mx then mx := np;
      if nn > !mx then mx := nn;
      if np > !b || nn > !b then (
        let d = Store.get store (Var.of_int (Array.unsafe_get cc (l + 7))) in
        (if np > !b then
           (* the counted positive terms [p0, q); true iff k <= lo *)
           let p0 = Array.unsafe_get cc (l + 4) and q = Array.unsafe_get cc l in
           let tq = cfirst_above cc tb p0 q d.Domain.lo in
           let o =
             np
             - (Array.unsafe_get cc (tb + (2 * tq) + 1)
               - Array.unsafe_get cc (tb + (2 * p0) + 1))
           in
           if o > !b then b := o);
        if nn > !b then
          (* the counted negative terms [r, p2); true iff k > hi *)
          let r = Array.unsafe_get cc (l + 2) and p2 = Array.unsafe_get cc (l + 6) in
          let tr = cfirst_above cc tb r p2 d.Domain.hi in
          let o =
            nn
            - (Array.unsafe_get cc (tb + (2 * p2) + 1)
              - Array.unsafe_get cc (tb + (2 * tr) + 1))
          in
          if o > !b then b := o)
  done;
  if Debug.enabled then
    Debug.check "D-0366: the open bound's early stop is the whole pass's" (fun () ->
        open_bound_full s store = (!mx, !b));
  set_cmx s !mx;
  s.cob <- !b;
  let len = Store.trail_length store in
  s.cob_len <- len;
  s.cob_wit <- (if len > 0 then Store.trail_entry store (len - 1) else Store.dummy_entry)

(* Whether [cob] still holds: nothing popped below the prefix it was taken on. *)
let cob_holds s store =
  let len = s.cob_len in
  len >= 0
  && Store.trail_length store >= len
  && (len = 0 || Store.trail_entry store (len - 1) == s.cob_wit)

(* The counting row's answer on its counts as they stand: the test of the section above,
   or the open test under BAGUETTE_PB_COUNT_OPEN. *)
let count_test s store =
  if not !count_open then
    cslack s < cmx s
    &&
    (count_max s;
     cslack s < cmx s)
  else if cslack s >= cmx s then false
  else if cslack s < 0 then true
  else if cob_holds s store && cslack s >= s.cob then (
    incr count_open_declined;
    false)
  else (
    count_open_bound s store;
    cslack s < s.cob
    ||
    (incr count_open_declined;
     false))

(* THE HYBRID (the section above): a counting row turned to a watch, inside an ask that
   declined. The requirements start empty and (a) chooses them over the current domains;
   the counting state is dropped (its records no longer undone, [cgen]), and every cell is
   touched for the engine, which syncs the slots at the end of the walk. [true] when (a)
   reached its condition; otherwise the row counts again, from the store. *)
let to_watch s store =
  let nv = Array.length s.wix.wvar in
  for j = 0 to nv - 1 do
    set_kp s j min_int;
    set_kn s j max_int
  done;
  Array.fill s.ap 0 nv 0;
  Array.fill s.an 0 nv 0;
  wv_clear s;
  s.wsum <- 0;
  s.wmx <- 0;
  s.wnf <- 0;
  s.cgen <- -1;
  new_epoch s;
  s.cob_len <- -1;
  s.wcase <- 2;
  sync_elig s;
  touch_all s;
  Propagator.keys_moved := true;
  if choose_a s store then (
    incr hyb_to_watch;
    if len_diag then ld_addn s.wrow.n_terms 9 1;
    true)
  else (
    incr hyb_to_watch_failed;
    if len_diag then ld_addn s.wrow.n_terms 10 1;
    count_resync s store;
    false)

(* Far from propagation by the counts: the counted mass at least twice the degree plus the
   largest count, so that a watch of about half the counted groups or fewer exists (the
   equal-groups case; with unequal groups (a) needs fewer). *)
let[@inline] far s = 2 * (s.wrow.degree + cmx s) <= cslack s + s.wrow.degree

(* PARTIAL COUNTING (D-0382): (J) failed on a partial row. Cells not counted are counted from
   the store, round the cells from [pcur], until the slack reaches the target; a cell whose
   terms are all false adds nothing and is left out. When (J) is still out of reach, every
   cell is counted from the store ([count_resync_all]) and the row is exact. Every cell whose
   state changes is touched (the engine brings its slots to the keys after the walk or the
   run). *)
let partial_extend s store =
  let nv = s.ctb / 8 in
  let mx = ref (cmx s) and j = ref s.pcur and n = ref 0 and out = ref (ppout s) in
  while !out > 0 && cslack s < partial_target s !mx && !n < nv do
    let jj = !j in
    (if not (counted s jj) then
       let c = count_fresh s store jj in
       if c = 0 then (
         set_kp s jj min_int;
         set_kn s jj max_int)
       else (
         set_cslack s (cslack s + c);
         if !fresh_mx > !mx then mx := !fresh_mx;
         decr out;
         touch s jj));
    incr n;
    j := if jj + 1 = nv then 0 else jj + 1
  done;
  set_cmx s !mx;
  set_ppout s !out;
  s.pcur <- !j;
  if cslack s < !mx then (
    if len_diag then ld_addn s.wrow.n_terms 10 1;
    count_resync_all s store;
    touch_all s)

(* PARTIAL COUNTING: a partial row's ask on cell [j], whose key failed over [d]: the cell
   counted again from [d], not logged; with count 0 it leaves the part (its keys the ones no
   slot has: the engine removes the asked entry in place, the other side's after the walk).
   Then (J), extended when it fails; the counting test once the row is exact. *)
let partial_ask s store j (d : Domain.t) =
  let cc = s.cc and b = 8 * j in
  let u = Array.unsafe_get s.cu j in
  let old =
    if u > 0 then
      let k = Array.unsafe_get s.kp j in
      if k = never_p || k = min_int then 0 else u
    else if u < 0 then
      let k = Array.unsafe_get s.kn j in
      if k = never_n || k = max_int then 0 else -u
    else Array.unsafe_get cc (b + 1) + Array.unsafe_get cc (b + 3)
  in
  ignore d;
  let c = count_fresh s store j in
  set_cslack s (cslack s - old + c);
  (* a count under the truth (a pop since it was taken) may come back above [cmx] *)
  if !fresh_mx > cmx s then set_cmx s !fresh_mx;
  if c = 0 then (
    set_kp s j min_int;
    set_kn s j max_int;
    set_ppout s (ppout s + 1);
    touch s j;
    Propagator.keys_moved := true);
  if cslack s >= cmx s then false
  else (
    count_max s;
    if cslack s >= cmx s then false
    else (
      Propagator.keys_moved := true;
      partial_extend s store;
      if preg s = 0 then count_test s store else false))

(* The engine's [wc_fail] for a counting row: cell [j]'s key failed over the domain [d],
   the current one; count it again, the record tagged with the last trail position (the
   tag rule of "THE UNDO", D-0357), and want the run iff the counter may allow a pruning
   (the section above). Under PARTIAL COUNTING a partial row's ask is [partial_ask]'s, and
   an exact row turns partial when the ask leaves its slack at FAR or more. *)
let count_fail s store j (d : Domain.t) =
  incr count_asks;
  if cdiag then cdiag_ask s store j d;
  let stale = s.cstale || s.cgen <> !ugen in
  if stale then (
    count_resync s store;
    if !partial_on then Propagator.keys_moved := true);
  let yes =
    if !partial_on && preg s = 1 then
      if stale then (* the count from the store read [d]: (J) holds after it *)
        false
      else partial_ask s store j d
    else (
      if not stale then count_cell s store ~tag:(Store.trail_length store - 1) j d;
      let yes = count_test s store in
      if
        (not yes) && !partial_on && cslack s >= Array.unsafe_get !ctab ((s.cslot * cw) + 7)
      then (
        (* EXACT to PARTIAL: (J) holds, the records go *)
        if len_diag then ld_addn s.wrow.n_terms 9 1;
        new_epoch s;
        set_preg s 1);
      yes)
  in
  let yes =
    if (not yes) && !hybrid_on && far s then
      if to_watch s store then false else count_test s store
    else yes
  in
  if yes then incr count_yes;
  if cdiag && yes then incr w_yes;
  if len_diag then (
    ld_addn s.wrow.n_terms 4 1;
    if yes then ld_addn s.wrow.n_terms 5 1);
  yes

(* THE UNIT ASK (D-0363): the engine's ask of a unit cell's slot entry ([Propagator.unit_decline],
   lib/core/engine.ml [keyed_fail]), answered from the table [ctab] and the key array the
   engine hands over, without the row's closure or record. It declines, and returns [true],
   exactly when [count_fail] would have counted the cell and declined without turning the
   row to a watch: the row counts, is not stale and is of this generation (ELIG), its key
   fails on [d] (a term counted is false), and with the slack lowered by the coefficient the
   counting test says no on its first comparison (the slack at least [cmx]: [count_test]
   answers [false] there in both its forms, before the open test reads anything) while the
   hybrid does not find the row far ([far]). It then writes what [count_fail] writes: the
   unit record ([gl_push_unit], the same tag), the slack, the key [never_p] / [never_n], and
   the ask counted. In every other case it writes nothing and returns [false], and the
   engine asks [wc_fail], which answers as before. So every answer, count, key and record is
   the one [wc_fail] gives, and I-P7 holds for its declines by the argument of "COUNTING
   PROPAGATION" (D-0346, D-0357). Under BAGUETTE_PB_COUNT_DIAG every ask goes to [wc_fail]
   (its diagnosis reads the row). *)
let unit_decline store slot j a keys k x (d : Domain.t) =
  slot >= 0 && (not cdiag)
  &&
  let tab = !ctab and b = slot * cw in
  Array.unsafe_get tab (b + 3) = !ugen
  (* [k] is [keys.(j)], from the engine's copy (D-0383): the row's key array is written
     below, not read *)
  && (if a > 0 then d.Domain.hi < k else d.Domain.lo >= k)
  &&
  let ua = if a > 0 then a else -a in
  let sl = Array.unsafe_get tab b - ua and mx = Array.unsafe_get tab (b + 1) in
  sl >= mx
  && (not
        (!hybrid_on
        && 2 * (Array.unsafe_get tab (b + 4) + mx) <= sl + Array.unsafe_get tab (b + 4)))
  &&
  (incr count_asks;
   incr count_unit_declined;
   if len_diag then ld_addn !ld_slot_n.(slot) 3 1;
   if Array.unsafe_get tab (b + 5) = 0 && sl < Array.unsafe_get tab (b + 7) then (
     let tag = Store.trail_length store - 1 in
     if tag >= !u_level1 then
       gl_push_unit store tag slot x (if a > 0 then 2 * j else (2 * j) + 1) ua k;
     Array.unsafe_set tab b sl;
     Array.unsafe_set keys j (if a > 0 then never_p else never_n))
   else (
     (* PARTIAL COUNTING (D-0382): the cell leaves the part, nothing logged (the engine
        removes the entry in place); an exact row at FAR turns partial first, a new epoch *)
     if Array.unsafe_get tab (b + 5) = 0 then (
       if len_diag then ld_addn !ld_slot_n.(slot) 9 1;
       incr cepoch;
       Array.unsafe_set tab (b + 2) !cepoch;
       Array.unsafe_set tab (b + 5) 1);
     Array.unsafe_set tab (b + 6) (Array.unsafe_get tab (b + 6) + 1);
     Array.unsafe_set tab b sl;
     Array.unsafe_set keys j (if a > 0 then min_int else max_int));
   true)

(* Every ask to [wc_fail]: the engine before D-0363, for test/unit/test_pb.ml's
   [test_unit_ask]. *)
let no_unit_decline (_ : Store.t) (_ : int) (_ : int) (_ : int) (_ : int array) (_ : int)
    (_ : int) (_ : Domain.t) =
  false

(* Set whatever the wake: only a counting row's entries carry a coefficient
   ([Propagator.watch_cells]' [wc_unit] is empty for every other row). *)
let () = Propagator.unit_decline := unit_decline

(* THE HYBRID, a watched row's ask on cell [c]: (a) chosen again with [c]'s failure named,
   the other requirements as they were (the section above says why the walk ends sound);
   declined when (a) holds, else the row counts again from the store and answers as a
   counting row. *)
let hybrid_fail s store c =
  incr hyb_asks;
  if cdiag then incr w_wasks;
  s.wnf <- 0;
  report_fail s c;
  let fails = s.wnf in
  s.wnf <- 0;
  Propagator.keys_moved := true;
  if len_diag then ld_addn s.wrow.n_terms 6 1;
  if choose_a ~fails ~named_all:false s store then (
    if len_diag then ld_addn s.wrow.n_terms 7 1;
    false)
  else (
    incr hyb_to_count;
    if len_diag then ld_addn s.wrow.n_terms 8 1;
    count_resync s store;
    let yes = count_test s store in
    if yes then incr count_yes;
    if cdiag && yes then incr w_yes;
    yes)

(* After a run of a counting row: its own prunings, the entries from [t0] on, which the
   engine does not ask it about (the self-wake veto), counted under the last trail position
   (D-0357). *)
let count_own s store t0 =
  (* PARTIAL COUNTING (D-0382): a partial row runs only stale (it never asks for a run); its
     counts are taken from the store all the same *)
  if s.cstale || s.cgen <> !ugen || (!partial_on && preg s = 1) then count_resync s store
  else
    let len = Store.trail_length store in
    for p = t0 to len - 1 do
      let e = Store.trail_entry store p in
      let j = find_var s.wix (Var.to_int e.Store.var) in
      if j >= 0 then count_cell s store ~tag:(len - 1) j (Store.get store e.Store.var)
    done

(* The invariant of the counter, under BAGUETTE_DEBUG at the start and the end of each run
   (every walk done): each key is the strongest counted threshold of its side ([never_p] /
   [never_n] when none and the side has terms), the counts their sums, [cmx] above each,
   [cslack] their sum minus the degree, and, the row not stale, every count AT MOST THE
   TRUTH ((i) of the section above). A stale row's counts may be above it (a run the
   engine made without asking: entries of its cells were not counted), and it counts every
   cell again before it answers an ask or ends a run. Exactness is not checked: a pop
   inside a walk's range leaves its counts low. *)
let count_ok s store =
  let t = s.wrow and w = s.wix in
  let c = w.wcum in
  let sum = ref 0 and ok = ref true and nunc = ref 0 and maxc = ref 0 in
  for j = 0 to Array.length w.wvar - 1 do
    let p0 = w.wfirst.(2 * j)
    and p1 = w.wfirst.((2 * j) + 1)
    and p2 = w.wfirst.((2 * j) + 2) in
    let kp = s.kp.(j) and kn = s.kn.(j) in
    (* a stale row under BAGUETTE_PB_HYBRID asks at every move: its keys are not cuts, and
       its cuts are read off its counts *)
    (* the cell's keys are the stale ones of [mark_stale] (a row stale from a run the engine
       made without asking keeps its cuts as keys) *)
    let skeys = s.cstale && ((p1 > p0 && kp = max_int) || (p2 > p1 && kn = min_int)) in
    (* PARTIAL COUNTING (D-0382): a cell not counted, its counts 0 and its cuts the ends *)
    let unc = !partial_on && kp = min_int && kn = max_int in
    if unc then incr nunc;
    let q =
      if unc then p0
      else if skeys then s.cc.(8 * j)
      else if kp = min_int || kp = never_p then p0
      else first_above t w p0 p1 kp
    in
    let r =
      if unc then p2
      else if skeys then s.cc.((8 * j) + 2)
      else if kn = max_int || kn = never_n then p2
      else first_above t w p1 p2 (kn - 1)
    in
    if (not unc) && (kp = min_int <> (p1 = p0) || kn = max_int <> (p2 = p1)) then
      ok := false;
    if
      (not skeys) && kp <> min_int && kp <> never_p
      && (q = p0 || t.kv.(w.wterm.(q - 1)) <> kp)
    then ok := false;
    if
      (not skeys) && kn <> max_int && kn <> never_n && (r = p2 || t.kv.(w.wterm.(r)) <> kn)
    then ok := false;
    (* a unit cell's counts are its keys', or [cc]'s from [mark_stale] on (THE UNIT CELLS) *)
    let incc = s.cu.(j) = 0 || (skeys && not unc) in
    let cnp = if incc then s.cc.((8 * j) + 1) else count_pos s j
    and cnn = if incc then s.cc.((8 * j) + 3) else count_neg s j in
    if cnp <> c.(q) - c.(p0) || cnn <> c.(p2) - c.(r) then ok := false;
    if incc && (s.cc.(8 * j) <> q || s.cc.((8 * j) + 2) <> r) then ok := false;
    (* THE LAYOUT's copy of the index (D-0360): the run bounds, the variable, and each
       position's threshold and cumulated coefficient *)
    if
      s.ctb <> 8 * Array.length w.wvar
      || s.cc.((8 * j) + 4) <> p0
      || s.cc.((8 * j) + 5) <> p1
      || s.cc.((8 * j) + 6) <> p2
      || s.cc.((8 * j) + 7) <> w.wvar.(j)
    then ok := false;
    for p = p0 to p2 - 1 do
      if
        s.cc.(s.ctb + (2 * p)) <> t.kv.(w.wterm.(p))
        || s.cc.(s.ctb + (2 * p) + 1) <> c.(p)
      then ok := false
    done;
    if s.cc.(s.ctb + (2 * p2) + 1) <> c.(p2) then ok := false;
    if cnp > cmx s || cnn > cmx s then ok := false;
    if (not !partial_on) && (kp <> min_int || kn <> max_int) <> wv_mem s j then
      ok := false;
    let d = Store.get store (Var.of_int w.wvar.(j)) in
    let tp = c.(first_above t w p0 p1 d.Domain.hi) - c.(p0)
    and tn = c.(p2) - c.(first_above t w p1 p2 d.Domain.lo) in
    if (not s.cstale) && (cnp > tp || cnn > tn) then ok := false;
    sum := !sum + cnp + cnn;
    maxc := Int.max !maxc (Int.max cnp cnn)
  done;
  (* PARTIAL COUNTING: the cells not counted, none for an exact row, and (J) for a partial
     one, over the largest count ([cmx] may be above it) *)
  !ok
  && cslack s = !sum - t.degree
  && ((not !partial_on)
     || !nunc = ppout s
        && (preg s = 0 || s.cstale || cslack s >= !maxc)
        && (preg s = 1 || !nunc = 0))

(* After a run: the choice kept while it holds (the section above), else made again. *)
(* Whether the choice still holds (the section above): (a) every requirement; (b) every
   non-false cut, while the trail is the choice's. *)
let still_holds s store =
  let w = s.wix in
  let hp, hn =
    if s.wcase = 1 then (s.kp, s.kn)
    else
      match s.whist with
      | Some h when Store.history_live h -> (s.cp, s.cn)
      | Some _ | None -> ([||], [||])
  in
  let vs = s.wvars and nvs = wv_len s in
  let ok = ref (Array.length hp > 0 || nvs = 0) and i = ref 0 in
  while !ok && !i < nvs do
    let j = Array.unsafe_get vs !i in
    let d = Store.get store (Var.of_int (Array.unsafe_get w.wvar j)) in
    if d.Domain.hi < Array.unsafe_get hp j || d.Domain.lo >= Array.unsafe_get hn j then
      ok := false;
    incr i
  done;
  !ok

(* After a run: the choice kept while it holds, else made again. *)
let rewatch s store =
  if s.wcase = 0 then (
    let w = windex_of ~slots:(not (!count_on && s.wdelta)) s.wrow in
    s.wix <- w;
    let nv = Array.length w.wvar in
    s.kp <- Array.make nv min_int;
    s.kn <- Array.make nv max_int;
    let counting = w.wplain && !count_on && s.wdelta in
    (* under BAGUETTE_PB_HYBRID a counting row may turn to a watch: the group watch's arrays
       too (D-0353) *)
    let watchable = (not counting) || !hybrid_on in
    if s.wdelta && watchable then (
      s.wvars <- Array.make nv 0;
      s.wvpos <- Array.make nv (-1);
      s.wvn <- 0);
    (* the group watch's own arrays, which a counting row never reads (D-0348) *)
    if watchable then (
      s.cp <- Array.make nv min_int;
      s.cn <- Array.make nv max_int;
      s.ap <- Array.make nv 0;
      s.an <- Array.make nv 0);
    if not w.wplain then choose_whole s
    else if counting then (
      if len_diag then (
        let t = s.wrow in
        let mass = Array.fold_left ( + ) 0 t.coef in
        ld_addn t.n_terms 0 1;
        ld_addn t.n_terms 1 t.n_terms;
        ld_addn t.n_terms 2 (1000 * t.degree / Int.max 1 mass);
        if Array.for_all (fun a -> a = 1) t.coef then ld_addn t.n_terms 21 1);
      s.cc <- count_layout s.wrow w;
      s.cu <- unit_layout w;
      s.cord <- cap_order w;
      s.ctb <- 8 * nv;
      slot_alloc s;
      count_resync s store)
    else choose s store)
  else if s.wcase <> 3 && not (still_holds s store) then choose s store

(* A row whose last choice was (a) is first asked whether (a) can be chosen again, the
   kept requirements first: if so the pass has nothing to do (the condition), and it is not
   made -- RoundingSat's watched propagation, which looks for new watches before it
   propagates. Otherwise the pass, and (b) after it (a pass only lowers non-false sums: (a)
   failed before it and fails after). Under BAGUETTE_DEBUG the skipped pass is checked
   idle by its snapshot. *)
module Learned_pb_watch = struct
  type t = wstate

  let name = Learned_pb.name
  let consistency = consistency
  let vars s = vars s.wrow

  let propagate0 s store =
    (* the failures named since the last run, consumed by this run (D-0344) *)
    let fails = if s.wnf > 0 then s.wnf else -1 in
    s.wnf <- 0;
    if s.wcase = 1 && choose_a ~fails s store then (
      Debug.check "D-0333: a row whose requirements meet the condition is idle" (fun () ->
          let t = s.wrow in
          let slack = snapshot store t (layout t) in
          let ok =
            slack >= 0
            && (scratch.n_open = 0
               || (slack >= scratch.max_open && scratch.max_open < max_int))
          in
          scratch.max_open <- max_int;
          ok);
      Propagator.Fixpoint)
    else if s.wcase = 1 then (
      let t0 = Store.trail_length store in
      let r = propagate s.wrow store in
      if len_diag then (
        ld_addn s.wrow.n_terms 13 1;
        match r with
        | Propagator.Fixpoint when Store.trail_length store = t0 -> ()
        | Propagator.Fixpoint | Propagator.Conflict _ -> ld_addn s.wrow.n_terms 14 1);
      (* THE HYBRID: a watched row whose watch cannot be chosen again counts *)
      if !hybrid_on && Array.length s.cc > 0 then (
        incr hyb_run_to_count;
        count_resync s store)
      else choose_b s store;
      r)
    else if s.wcase = 4 then (
      incr count_runs;
      if cdiag then incr w_runs;
      Debug.check "D-0346: a counting row's counts at the start of a run" (fun () ->
          count_ok s store);
      let t0 = Store.trail_length store in
      let r = propagate s.wrow store in
      (if cdiag then
         match r with
         | Propagator.Fixpoint when Store.trail_length store = t0 -> incr w_idle
         | Propagator.Fixpoint | Propagator.Conflict _ -> ());
      if len_diag then (
        ld_addn s.wrow.n_terms 11 1;
        match r with
        | Propagator.Fixpoint when Store.trail_length store = t0 -> ()
        | Propagator.Fixpoint | Propagator.Conflict _ -> ld_addn s.wrow.n_terms 12 1);
      count_own s store t0;
      Debug.check "D-0346: a counting row's counts are its keys' and the truth" (fun () ->
          count_ok s store);
      r)
    else
      let r = propagate s.wrow store in
      rewatch s store;
      r

  let propagate s store =
    if cdiag && s.wcase <> 4 then (
      (* BAGUETTE_PB_COUNT_DIAG (D-0353): a run of a watched row, idle or not *)
      incr w_wruns;
      let t0 = Store.trail_length store in
      let r = propagate0 s store in
      (match r with
      | Propagator.Fixpoint when Store.trail_length store = t0 -> incr w_widle
      | Propagator.Fixpoint | Propagator.Conflict _ -> ());
      r)
    else propagate0 s store
end

(* The advisor of a row packed as [Learned_pb_watch]: a change of [v] is wanted iff a
   requirement on [v] fails now (every change before the first choice). *)
let watch_advisor s : Propagator.advisor =
  let ask store v =
    s.wcase = 0
    ||
    let j = find_var s.wix (Var.to_int v) in
    j >= 0
    &&
    let d = Store.get store v in
    d.Domain.hi < Array.unsafe_get s.kp j || d.Domain.lo >= Array.unsafe_get s.kn j
  in
  { Propagator.ask; watched = None; watch_set = Some (fun () -> s.wslots) }

(* The keys of a row packed as [Learned_pb_watch] under BAGUETTE_PB_WAKE=keyed
   ([Propagator.inst_watch_keys]): each slot's cell, and the two arrays [watch_advisor]
   reads, [kp] and [kn], themselves. They are allocated once, at the row's first run
   ([rewatch]), and only written after, by the row's own runs. Making them marks the row
   [wdelta] (D-0344): its set is the engine's to follow by delta. *)
let watch_keys s =
  (* only before the first run, which sizes the set by the mode (a test that asks for the
     keys of a row already running keeps it on the sorted set) *)
  if s.wcase = 0 then s.wdelta <- true;
  fun () ->
    {
      Propagator.wc_cell = s.wcell;
      wc_hi = s.kp;
      wc_lo = s.kn;
      wc_var = s.wix.wvar;
      wc_take = take_touched s;
      wc_fail =
        (fun store c d ->
          if s.wcase = 4 then count_fail s store c d
          else if s.wcase = 1 && !hybrid_on && Array.length s.cc > 0 then
            hybrid_fail s store c
          else (
            if cdiag then incr w_wasks;
            report_fail s c;
            true));
      wc_full =
        (fun () ->
          if s.wcase = 4 then (
            s.cstale <- true;
            sync_elig s)
          else report_full s);
      wc_unit = s.cu;
      wc_slot = s.cslot;
      wc_remove = (fun () -> slot_free s);
      wc_bind =
        (fun kc pos ->
          s.ekc <- kc;
          s.epos <- pos;
          if s.cslot >= 0 then (
            !cbpos.(s.cslot) <- pos;
            !cbkc.(s.cslot) <- kc));
    }

(* D-0367: THE FREE SEARCH'S DEFAULTS of this module's switches of `C'` (BAGUETTE_PB_WAKE=count,
   BAGUETTE_PB_HYBRID=on, BAGUETTE_PB_COUNT_OPEN=on, and the integer terms' batches that
   BAGUETTE_PB_ONLY=on implies), called once by [Search.free_search_pb_defaults] before anything
   is compiled, so before any learned row exists. A switch given in the environment, even to
   its former default, wins. [set_wake] sets every value read from the wake mode, as the
   start-up reads above set them from the environment. *)
let set_wake m =
  wake_mode := m;
  (quick_enabled := match m with Wake_all | Wake_watch | Wake_keyed -> true | _ -> false);
  since_wanted := wake_diag || (m <> Wake_all && m <> Wake_watch && m <> Wake_keyed);
  watch_wanted := m = Wake_watch || m = Wake_keyed || m = Wake_count;
  count_on := m = Wake_count;
  keys_on := m = Wake_keyed || m = Wake_count;
  if m = Wake_count then Propagator.before_propagate := count_hook

let free_search_default () =
  let unset n = match Sys.getenv_opt n with None | Some "" -> true | Some _ -> false in
  if unset "BAGUETTE_PB_WAKE" then set_wake Wake_count;
  if unset "BAGUETTE_PB_HYBRID" then hybrid_on := not !partial_on;
  if unset "BAGUETTE_PB_COUNT_OPEN" then count_open := true;
  if unset "BAGUETTE_PB_TERMS" && unset "BAGUETTE_PB_ONLY" then batch_false := true
