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

(* From parallel lists, in term order: the coefficients, the atoms, and the literal each
   atom renders to. *)
let finish (coefs : int list) (atoms : atom list) (lits : Lit.t list) degree =
  let coef = Array.of_list coefs in
  let n = Array.length coef in
  let av = Array.of_list atoms in
  let xv = Array.map (fun a -> a.x) av
  and kv = Array.map (fun a -> a.k) av
  and dlo = Array.map (fun a -> a.decl_lo) av
  and dhi = Array.map (fun a -> a.decl_hi) av in
  let pv = Bytes.init n (fun i -> if av.(i).positive then '\001' else '\000') in
  {
    degree;
    n_terms = n;
    coef = share coef;
    xv;
    kv = share kv;
    pv;
    dlo = share dlo;
    dhi = share dhi;
    lits = Array.of_list lits;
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
let of_terms store ~decl ~degree (raw : (int * Lit.t) list) : t option =
  let rec go cs atoms lits = function
    | [] -> Some (finish (List.rev cs) (List.rev atoms) (List.rev lits) degree)
    | (c, l) :: rest -> (
        if c <= 0 then go cs atoms lits rest
        else
          match atom_of store ~decl l with
          | None -> None
          (* The literal handed over is the one kept, shared with the caller's row (the
             flat learned-row layout of D-0226). [pb_lit a] is equal to it ([atom_of]
             reads [k] and the polarity off it and nothing else), so the explanations
             built from either are the same. *)
          | Some a -> go (c :: cs) (a :: atoms) (l :: lits) rest)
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
let status_at store t i =
  let d = Store.get store (Array.unsafe_get t.xv i) and k = Array.unsafe_get t.kv i in
  if positive_at t i then
    if d.Domain.lo >= k then Sat_lit else if d.Domain.hi < k then Unsat_lit else Open
  else if d.Domain.hi < k then Sat_lit
  else if d.Domain.lo >= k then Unsat_lit
  else Open

let falsified_at store t i =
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
let rec next_free store t i =
  if i >= t.n_terms then i
  else if falsified_at store t i then next_free store t (i + 1)
  else i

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
  match Sys.getenv_opt "BAGUETTE_PB_WAKE" with
  | None | Some ("" | "all" | "watch") -> true
  | _ -> false

let quick_quiet store t w =
  quick_enabled && w.plain && w.cbound < max_int && w.groups = None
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

type wake = Wake_all | Wake_false | Wake_new | Wake_slack | Wake_watch

let wake_mode =
  match Sys.getenv_opt "BAGUETTE_PB_WAKE" with
  | None | Some ("" | "all") -> Wake_all
  | Some "false" -> Wake_false
  | Some "new" -> Wake_new
  | Some "slack" -> Wake_slack
  | Some "watch" -> Wake_watch
  | Some s ->
      prerr_endline
        (Printf.sprintf
           "baguette: BAGUETTE_PB_WAKE=%S is not a setting. Use all, false, new, slack \
            or watch."
           s);
      exit 2

let wake_diag =
  match Sys.getenv_opt "BAGUETTE_PB_WAKE_DIAG" with
  | Some ("1" | "on") -> true
  | _ -> false

let () =
  if wake_diag then
    at_exit (fun () ->
        Printf.eprintf
          "diag: learned_pb_wakes mode=%s asks=%d with_false=%d with_new=%d\n%!"
          (match wake_mode with
          | Wake_all -> "all"
          | Wake_false -> "false"
          | Wake_new -> "new"
          | Wake_slack -> "slack"
          | Wake_watch -> "watch")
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

let windex_of t =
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
    match wake_mode with
    | Wake_slack -> (
        match propagate s.row store with
        | Propagator.Fixpoint as r ->
            settle s store;
            r
        | Propagator.Conflict _ as r ->
            s.last <- None;
            r)
    | Wake_all | Wake_false | Wake_new | Wake_watch ->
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
      match wake_mode with
      | Wake_all | Wake_watch -> true
      | Wake_false -> f
      | Wake_new -> n
      | Wake_slack -> since_slack store s v)
    else
      match wake_mode with
      | Wake_all | Wake_watch -> true
      | Wake_false -> false_now store s v
      | Wake_new -> since_new store s v
      | Wake_slack -> since_slack store s v
  in
  { Propagator.ask; watched = None; watch_set = None }

(* Whether [Learned.pb_instance] packs [Learned_pb_since] with [since_advisor] (the switch
   or the diagnosis) or [Learned_pb] with the engine's default. *)
let since_wanted = wake_diag || (wake_mode <> Wake_all && wake_mode <> Wake_watch)

(* ------------------------------------------------------------------------------------
   WATCHED PROPAGATION of a learned row (D-0328), BAGUETTE_PB_WAKE=watch.

   The row WATCHES a set of its terms and the engine asks it only on the slots that can
   falsify one of them ([Propagator.inst_watch_set]): `x >= k` is falsified by an upper
   bound move ([Propagator.watch_hi]), `x <= k - 1` by a lower one ([watch_lo]).

   THE RULE. After every run the watches are chosen again. With [target = degree +
   cbound] ([cbound] bounds every open group sum a [snapshot] can find), the row scans
   its terms from where the last scan found its first non-false one, round the row, and
   watches non-false terms until their coefficients reach [target]. When the non-false
   terms cannot reach it, it watches EVERY term, false ones included.

   WHY I-P7 HOLDS (the advisor declines only when a run would do nothing). The advisor
   says yes to a change of [v] iff a watched term on [v] is false now. (a) Watches that
   reach [target]: while no watched term is falsified, the slack is at least the watched
   sum minus the degree, at least [cbound], at least every open group sum, so [pass]
   does nothing ([pass]'s own exit), whatever the unwatched terms do. (b) Every term
   watched: a declined change falsified no term since the last run, which left the row at
   its own fixpoint ([propagate] reruns itself while it moves something), and a run whose
   falsified set has not grown does nothing. A backtrack only un-falsifies terms: in (a)
   the watched sum can only grow; in (b) everything is watched; and a row that ran above
   the level the search goes back to is in a state that held at that level, which the
   engine's re-seeding after a backtrack covers as it does for a learned clause. Under
   BAGUETTE_DEBUG the engine checks the claim after every run and runs every declined
   wake ([Engine.check_declined]).

   Same answers as the default wake, so the same deductions; the ORDER in which the
   engine runs instances can differ (a row is no longer queued on every change), hence
   other trees and proofs. A switch. *)
type wstate = {
  wrow : t;
  mutable wterms : int array;  (** the watched terms, by index *)
  mutable wslots : Propagator.watch array;  (** their slots, as the engine wants them *)
  mutable wpartial : bool;
      (** the watched NON-FALSE terms reached [target] at the last choice (case (a)) *)
  mutable wnf : int;  (** in case (b), how many watched terms were non-false then *)
  wdistinct : Propagator.watch array;
      (** the row's distinct slots, sorted: the engine wants a SORTED, DISTINCT set *)
  wslot_ix : int array;  (** term -> the index of its slot in [wdistinct] *)
  wmark : Bytes.t;  (** scratch over [wdistinct], all zero between calls *)
}

let watch_wanted = wake_mode = Wake_watch

let slot_of t i =
  if positive_at t i then Propagator.watch_hi (Array.unsafe_get t.xv i)
  else Propagator.watch_lo (Array.unsafe_get t.xv i)

(* The watched terms [ts] and their slots, sorted and distinct, by marking the slot
   indices of [ts] and reading the marks in order: no sort, the engine none either. *)
let set_watches s ts =
  s.wterms <- ts;
  let m = s.wmark in
  let c = ref 0 in
  Array.iter
    (fun i ->
      let k = Array.unsafe_get s.wslot_ix i in
      if Bytes.unsafe_get m k = '\000' then (
        Bytes.unsafe_set m k '\001';
        incr c))
    ts;
  let out = Array.make !c 0 and j = ref 0 in
  Array.iteri
    (fun k sl ->
      if Bytes.unsafe_get m k <> '\000' then (
        Bytes.unsafe_set m k '\000';
        Array.unsafe_set out !j sl;
        incr j))
    s.wdistinct;
  s.wslots <- out

(* The trail position at which term [i], false now, became false. *)
let false_pos store t i =
  let v = Array.unsafe_get t.xv i and k = Array.unsafe_get t.kv i in
  if positive_at t i then Store.var_support store v ~is_lower:false ~value:(k - 1)
  else Store.var_support store v ~is_lower:true ~value:k

(* The watches after a run, INCREMENTALLY: kept as they are while they still prove what
   they proved ((a): their non-false coefficients reach [target]; (b): none of them was
   falsified since, counted by [wnf]); otherwise chosen again. (a) the non-false watched
   terms first, then other non-false terms from the last scan's start, round the row,
   until [target]. (b) when the non-false terms cannot reach it: every non-false term,
   then the false terms LATEST FALSIFIED FIRST until the watched coefficients reach
   [target] (or every term). A false term left unwatched was falsified before every
   watched false one, so a backtrack that makes it non-false makes them all non-false,
   and the watched non-false sum is then the whole watched sum, at least [target]: case
   (a) holds again, as a clause's two watches hold after a backtrack (Clause.Learned_clause,
   [rewatch]). *)
let rewatch_set s store =
  let t = s.wrow in
  let w = layout t in
  let n = t.n_terms in
  let nonfalse_watched () =
    let c = ref 0 and sum = ref 0 in
    Array.iter
      (fun i ->
        if not (falsified_at store t i) then (
          incr c;
          sum := !sum + Array.unsafe_get t.coef i))
      s.wterms;
    (!c, !sum)
  in
  if (not w.plain) || w.cbound = max_int || t.degree > max_int - w.cbound then (
    if Array.length s.wterms <> n then set_watches s (Array.init n Fun.id);
    s.wpartial <- false)
  else
    let target = t.degree + w.cbound in
    let c, sum0 = nonfalse_watched () in
    if (s.wpartial && sum0 >= target) || ((not s.wpartial) && c = s.wnf) then ()
    else
      let mark = Bytes.make n '\000' in
      let picked = ref [] and sum = ref 0 in
      Array.iter
        (fun i ->
          if not (falsified_at store t i) then (
            Bytes.unsafe_set mark i '\001';
            picked := i :: !picked;
            sum := !sum + Array.unsafe_get t.coef i))
        s.wterms;
      let s0 = t.scan.f1 in
      let s0 = if s0 >= 0 && s0 < n then s0 else 0 in
      let i = ref s0 and cnt = ref 0 in
      while !sum < target && !cnt < n do
        let j = !i in
        if Bytes.unsafe_get mark j = '\000' && not (falsified_at store t j) then (
          Bytes.unsafe_set mark j '\001';
          picked := j :: !picked;
          sum := !sum + Array.unsafe_get t.coef j);
        incr cnt;
        i := if j + 1 = n then 0 else j + 1
      done;
      if !sum >= target then (
        set_watches s (Array.of_list !picked);
        s.wpartial <- true)
      else
        (* (b): every non-false term is picked (the scan went round the row) *)
        let nf = List.length !picked in
        let falses = ref [] in
        for j = 0 to n - 1 do
          if Bytes.unsafe_get mark j = '\000' then
            falses := (false_pos store t j, j) :: !falses
        done;
        let falses = List.sort (fun (p, _) (q, _) -> Int.compare q p) !falses in
        let total = ref !sum and acc = ref !picked in
        List.iter
          (fun (_, j) ->
            if !total < target then (
              acc := j :: !acc;
              total := !total + Array.unsafe_get t.coef j))
          falses;
        set_watches s (Array.of_list !acc);
        s.wpartial <- false;
        s.wnf <- nf

module Learned_pb_watch = struct
  type t = wstate

  let name = Learned_pb.name
  let consistency = consistency
  let vars s = vars s.wrow

  let propagate s store =
    let r = propagate s.wrow store in
    rewatch_set s store;
    r
end

let watch_of row =
  let n = row.n_terms in
  let all = Array.init n (fun i -> slot_of row i) in
  let sorted = Array.copy all in
  Array.sort Int.compare sorted;
  let distinct =
    let l = ref [] in
    Array.iteri (fun i x -> if i = 0 || x <> sorted.(i - 1) then l := x :: !l) sorted;
    Array.of_list (List.rev !l)
  in
  let ix x =
    let lo = ref 0 and hi = ref (Array.length distinct - 1) in
    while !lo < !hi do
      let m = (!lo + !hi) lsr 1 in
      if distinct.(m) < x then lo := m + 1 else hi := m
    done;
    !lo
  in
  let s =
    {
      wrow = row;
      wterms = [||];
      wslots = [||];
      wpartial = false;
      wnf = -1;
      wdistinct = distinct;
      wslot_ix = Array.map ix all;
      wmark = Bytes.make (Array.length distinct) '\000';
    }
  in
  set_watches s (Array.init n Fun.id);
  s

(* The advisor of a row packed as [Learned_pb_watch]: a change of [v] is wanted iff a
   watched term on [v] is false now. *)
let watch_advisor s : Propagator.advisor =
  let ask store v =
    let t = s.wrow and ts = s.wterms in
    let r = ref false and k = ref 0 in
    while (not !r) && !k < Array.length ts do
      let i = Array.unsafe_get ts !k in
      if Var.equal (Array.unsafe_get t.xv i) v && falsified_at store t i then r := true;
      incr k
    done;
    !r
  in
  { Propagator.ask; watched = None; watch_set = Some (fun () -> s.wslots) }
