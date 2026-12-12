(* cumulative(s, d, r, cap): at every time point t, the tasks running at t -- task i runs
   over [s_i, s_i + d_i - 1] -- use at most [cap] of the resource, task i using [r_i].
   Durations, resources and the capacity are CONSTANTS; the starts are variables or
   constants.  disjunctive(s, d) is the case cap = 1, r_i = 1 and reaches this module
   through mznlib/fzn_disjunctive*.mzn; there is one propagator, not two.

   Consistency level: CHECKING ([consistency] below; time-table filtering, section
   "Consistency level"). Governed by docs/SPEC.md 3.2 (consistency levels) and 3.3
   (explanations). Proof shape: a push is one `pol` over ONE capacity row plus the
   ladder chains of the tasks in it, written ahead of its trace line under
   [Store.deriving_ahead], so the family is [Needs_derivation] in the I-X10
   classification table of test/unit/test_trace.ml (a pruning that rests on more than
   one constraint, here the row and the ladder, and must put its derivation on the page
   before its trace line).

   The design record is D-0096 (task M4-T10: cumulative as time-table filtering over
   order-literal capacity rows, with its census of the Challenge instances and its
   worked proof). The module is shaped on lib/core/prop/gcc.ml, whose rule A (interval
   capacity) this module's derivation IS with a coefficient per task. Read gcc.ml's
   header first: what is not restated here is the same there, deliberately; the helpers
   below are gcc's with r_i threaded through, not a second design.

   ---------------------------------------------------------------------------
   Consistency level: [Checking]
   ---------------------------------------------------------------------------

   The filtering is TIME-TABLE: the compulsory part of task i is
   [hi(s_i), lo(s_i) + d_i - 1], the profile at t is the resource of the tasks whose
   compulsory part contains t, and a task j that would overload the profile at t is
   pushed off t.  That is not bounds consistency (which is NP-hard for cumulative), it is
   not edge-finding, energetic reasoning or not-first/not-last (each left to a later
   roadmap row by D-0096 section 5), and it is all this module does. What [Checking]
   obliges it delivers: with every start fixed, every task's compulsory part is its whole
   run, so an overloaded time point is a profile of fixed tasks and the push it causes
   empties a domain.

   ---------------------------------------------------------------------------
   The model rows: one per time point, over ORDER literals, and no auxiliary
   ---------------------------------------------------------------------------

   "task i runs at t" is "s_i in [t - d_i + 1, t]", and over the order encoding that is
   the indicator

     I_i(t)  =  s_i_ge_(a_i')  -  s_i_ge_(b_i' + 1),   a_i' = max(t - d_i + 1, dlo_i)
                                                       b_i' = min(t, dhi_i)

   -- gcc's identity (its counting rows live in the order encoding, D-0078) over an
   interval instead of a value.  `s_ge_dlo` is the constant 1 and `s_ge_(dhi+1)` the
   constant 0, so a clipped end contributes a constant, folded into the right-hand side.
   [make] posts, for every t at which the tasks that MAY run (by declared windows) carry
   more than [cap],

     sum_i r_i I_i(t)  <=  cap - (fixed-start load at t) - (folded constants)

   and nothing else: no `o_it` Boolean, no reification, no direct encoding.  A t at which
   the may-load is within [cap] gets no row because no assignment can violate it and no
   derivation would cite it.

   ---------------------------------------------------------------------------
   The derivation of a push (D-0096 section 3, with the checker's verdicts)
   ---------------------------------------------------------------------------

   j is pushed off t when C + r_j > avail(t), where C is the resource of the OTHER tasks
   compulsory at t and avail(t) = cap - fixed load.  In `>=` form the row is
   `- sum_i r_i I_i >= - avail(t) + folded`.  Add

     1. r_i x the at-least-one `I_i >= 1` of every compulsory i -- its two bound facts
        walked onto a_i' and b_i' + 1 by ladder chains ([alo_summands]); a ROOT bound is
        then cancelled with [Defining] (the constructor that cites the line the root
        established, D-0064) and a decision's is left in the row and carried by the
        Reason (gcc's [Gcc.bound_cancels]);
     2. r_k x the free `I_k >= 0` of every other task in the row: the rung chain from
        a_k' to b_k' + 1, or one literal axiom at a clipped end ([drop_summands]);

   which leaves `r_j ~s_j_ge_(a_j') + r_j s_j_ge_(t+1) >= C - avail + r_j` (plus the
   non-root leftovers).  ONE division by r_j rounds the degree to 1 exactly when
   C + r_j > avail -- the test the propagator made.  j's own bound, walked onto a_j',
   then cancels the first literal and what is left is `s_j >= t + 1` (the upper push is
   the mirror, `s_j <= t - d_j`), lifted by [ladder_lift] into the currency of a bound
   fact, a chain of order literals (D-0010).

   OVERLOAD is the same derivation: a task compulsory at an overloaded t is pushed off t,
   past its own upper bound, and its residue is closed by that upper bound (gcc's "one
   more line"), so [Store.apply]'s [Failed] arm carries a real derivation and no `rup`
   conflict line claims a counting argument.

   NO NEW [Explanation] CONSTRUCTOR: [Combine]/[Weaken]/[Model_row]/[Defining]/[Clause].

   ---------------------------------------------------------------------------
   Why every push is made under [Store.deriving_ahead]
   ---------------------------------------------------------------------------

   Measured in D-0096 on a satisfiable four-task scene: the bare trace line of a push is
   REFUSED by 3.0.2 ("not implied by reverse unit propagation") as soon as two tasks in
   the row are neither compulsory nor the target -- "an indicator is never negative" is
   the ladder, a second constraint, and unit propagation cannot sum it.  With ONE such
   task it propagates, which is how gcc's rule C lower push hid until the corpus
   rejections of D-0084 exposed it.  So the push always runs under [deriving_ahead] and
   [Trace.derive_ahead] writes the [pol] first.

   ---------------------------------------------------------------------------
   Snapshots (I-X6: an explanation reads a snapshot, never live domains)
   ---------------------------------------------------------------------------

   As in gcc: every number a derivation reads is frozen into a [snap] at the moment of the
   push, and the thunk reads nothing from the store afterwards.  The row ids and the
   ladder ids are written once, before the first decision, and never move. *)

module Lit = Baguette_proof.Lit
module Encoding = Baguette_proof.Encoding
module Opb = Baguette_proof.Opb

(* ---------------------------------------------------------------------- the instance *)

(* How a caller names a task's start: a variable of the store, or a constant. *)
type start = Start of Var.t | Fixed of int

(* A MOVABLE task: its start is a variable declared over more than one value.  A fixed
   start -- a constant, or a one-value variable -- is folded into the rows' right-hand
   sides as load and is not a task of the propagator. *)
type task = { x : Var.t; name : string; dlo : int; dhi : int; dur : int; res : int }

(* One posted capacity row: at time [rt], the movable tasks may use at most [avail]
   (the capacity less the fixed-start load at [rt]).  [cid] is the row's id. *)
type row = { rt : int; avail : int; cid : int }

(* A task's bounds as one pass read them (section "Snapshots" of the header). *)
type snap = {
  s_task : task;
  s_name : string;
  s_dlo : int;
  s_dhi : int;
  s_lo : int;
  s_hi : int;
  s_lo_root : bool;
  s_hi_root : bool;
}

(* What a push read, frozen. Filled by [pass] and read by [pb_row]. *)
type pushed = {
  p_row : row;
  p_halls : snap list; (* the OTHER tasks compulsory at the point *)
  p_others : snap list; (* every remaining task of the row but the target *)
  p_y : snap; (* the target *)
  p_lower : bool;
}

(* The LOG of the pushes, for [pb_row] (D-0321): [at.(i)] is what the push that wrote
   trail entry [i] read, and [failed] what the last reported overload read, with the
   trail's length when it was reported. A slot is overwritten by the next push of this
   instance that lands at the same position; an entry at position [i] that names this
   instance was written by the push recorded in [at.(i)], because every push that lands
   records itself and nothing else writes an entry in this instance's name (I-T4). *)
type logged =
  | Tt of pushed
  | Derived of Var.t option * (Baguette_proof.Lit.t option -> Propagator.pb_row option)
(* An inference of another rule over these rows (the energy rules of
   cumulative_energy.ml): the variable it moved, [None] for a conflict, and its row
   for a pivot, built from what the inference froze. *)

type log = { mutable at : logged option array; mutable failed : (int * logged) option }

type t = {
  tasks : task array;
  rows : row option array; (* indexed by [rt - t0] *)
  t0 : int;
  enc : Encoding.t;
  log : log;
  mutable supply : int array;
      (* For the energy rules (lib/core/prop/cumulative_energy.ml, D-0322): prefix sums of
         what one time point can supply to the movable tasks, built at the first use and
         empty until then. A constant of the model. *)
  ground : int option;
      (* the id of a row with NO literal that is false -- fixed-start load alone exceeds
         the capacity -- which nothing can be pushed against; reported as the conflict
         `pol <cid>` on the first run, [Linear]'s ground-contradiction route. *)
  overload : (int * int) option;
      (* The id and time of a row WITH literals whose fixed-start load alone exceeds the
         capacity ([avail < 0]). It is false whatever the movable tasks do, but [pass]
         only reads times inside a movable task's own window, so it needs its own report
         (added by M22-review-T2). [propagate] reports it on the first run: the row plus
         each task's free [I_k >= 0] ([drop_summands]) closes to [0 >= -avail]. *)
}

let name = "cumulative"
let consistency = Propagator.Checking
let vars t = Array.to_list (Array.map (fun tk -> tk.x) t.tasks)
let range a b = List.init (Int.max 0 (b - a + 1)) (fun i -> a + i)

(* Merge repeated literals (the same start in two tasks) so the .opb row names each once.
   The row is the same linear form either way; the per-task derivation sums to it. *)
let merge_terms terms =
  let tbl = Hashtbl.create 16 in
  let order = ref [] in
  List.iter
    (fun (c, l) ->
      match Hashtbl.find_opt tbl l with
      | Some c0 -> Hashtbl.replace tbl l (c0 + c)
      | None ->
          Hashtbl.add tbl l c;
          order := l :: !order)
    terms;
  List.filter_map
    (fun l ->
      let c = Hashtbl.find tbl l in
      if c = 0 then None else Some (c, l))
    (List.rev !order)

(* Task [tk]'s indicator at [time], as the capacity row holds it in `<=` form: its terms
   and the resource a clipped low end folds into the right-hand side, or [None] when the
   task cannot run at [time] by its declared range. ONE definition, read by [make] for
   the .opb row and by [pb_row] for the same row handed to PB conflict analysis, so the
   two cannot drift apart. *)
let indicator_terms tk ~time =
  let a' = Int.max (time - tk.dur + 1) tk.dlo and b' = Int.min time tk.dhi in
  if a' > b' then None
  else
    Some
      ( ((if a' > tk.dlo then [ (tk.res, Lit.ge tk.name a') ] else [])
        @ if b' < tk.dhi then [ (-tk.res, Lit.ge tk.name (b' + 1)) ] else []),
        if a' > tk.dlo then 0 else tk.res )

(* Builds the instance AND posts its capacity rows into [enc].  Called at compile time,
   before [Encoding.start_proof], like every other model row.  [specs] is
   (start, duration, resource); a task with a zero duration or a zero resource uses
   nothing and is dropped, which is std's own `Tasks` filter.  A negative duration,
   resource or capacity is the caller's to refuse with a source position; here it is an
   [Invalid_argument]. *)
let make store enc ~cap (specs : (start * int * int) list) =
  if cap < 0 then invalid_arg "Cumulative.make: the capacity must be >= 0";
  List.iter
    (fun (_, d, r) ->
      if d < 0 || r < 0 then
        invalid_arg "Cumulative.make: durations and resources must be >= 0")
    specs;
  let live = List.filter (fun (_, d, r) -> d > 0 && r > 0) specs in
  let fixed = ref [] and movable = ref [] in
  List.iter
    (fun (s, d, r) ->
      match s with
      | Fixed n -> fixed := (n, d, r) :: !fixed
      | Start x ->
          let dm = Store.get store x in
          let lo = Domain.lo dm and hi = Domain.hi dm in
          if lo = hi then fixed := (lo, d, r) :: !fixed
          else
            movable :=
              { x; name = Store.name store x; dlo = lo; dhi = hi; dur = d; res = r }
              :: !movable)
    live;
  let fixed = List.rev !fixed and tasks = Array.of_list (List.rev !movable) in
  let starts =
    List.map (fun (n, _, _) -> n) fixed
    @ Array.to_list (Array.map (fun tk -> tk.dlo) tasks)
  in
  let ends =
    List.map (fun (n, d, _) -> n + d) fixed
    @ Array.to_list (Array.map (fun tk -> tk.dhi + tk.dur) tasks)
  in
  match starts with
  | [] ->
      {
        tasks;
        rows = [||];
        t0 = 0;
        enc;
        log = { at = [||]; failed = None };
        supply = [||];
        ground = None;
        overload = None;
      }
  | _ ->
      let t0 = List.fold_left Int.min max_int starts in
      let t1 = List.fold_left Int.max min_int ends in
      let rows = Array.make (Int.max 0 (t1 - t0)) None in
      let ground = ref None and overload = ref None in
      for t = t0 to t1 - 1 do
        let fixed_load =
          List.fold_left
            (fun acc (n, d, r) -> if n <= t && t < n + d then acc + r else acc)
            0 fixed
        in
        let may = ref fixed_load and folded = ref 0 and terms = ref [] in
        Array.iter
          (fun tk ->
            match indicator_terms tk ~time:t with
            | None -> ()
            | Some (its, fold) ->
                may := !may + tk.res;
                folded := !folded + fold;
                terms := List.rev_append its !terms)
          tasks;
        if !may > cap then (
          let avail = cap - fixed_load in
          let terms = merge_terms (List.rev !terms) in
          let cid = Encoding.add_constraint enc (Opb.le terms (avail - !folded)) in
          rows.(t - t0) <- Some { rt = t; avail; cid };
          if terms = [] && !folded > avail && !ground = None then ground := Some cid
          else if avail < 0 && !overload = None then overload := Some (cid, t))
      done;
      {
        tasks;
        rows;
        t0;
        enc;
        log = { at = [||]; failed = None };
        supply = [||];
        ground = !ground;
        overload = !overload;
      }

let row_at t time =
  let i = time - t.t0 in
  if i < 0 || i >= Array.length t.rows then None else t.rows.(i)

(* ------------------------------------------------------------------------ snapshots *)

(* Whether a bound was established at the root: [Store.at_root], one comparison. It
   gives the same answer as [Store.level_of_index sup = 0], a binary search over the open
   levels, by I-T2 (the level marks are monotone, so an entry is at level 0 iff it
   precedes the first mark). The comparison is used because the search, asked twice per
   task per snapshot, was 12 % of this module's samples on rcpsp without learning or
   proof, in D-0207's profile of where the cost per node goes. D-0214 (a batch of
   per-node savings) made the change in Element, Cumulative and Gcc, the one alldiff.ml
   had made for request 1 of the --no-proof audit (D-0161). *)
let established_at_root store v ~lower =
  let sup = if lower then Store.lo_support store v else Store.hi_support store v in
  sup = Store.no_support || Store.at_root store sup

let snap_of store tk =
  let d = Store.get store tk.x in
  {
    s_task = tk;
    s_name = tk.name;
    s_dlo = tk.dlo;
    s_dhi = tk.dhi;
    s_lo = Domain.lo d;
    s_hi = Domain.hi d;
    s_lo_root = established_at_root store tk.x ~lower:true;
    s_hi_root = established_at_root store tk.x ~lower:false;
  }

(* The task's window at t, clipped to its declared range: [a', b'], empty when a' > b'. *)
let window s ~time = (Int.max (time - s.s_task.dur + 1) s.s_dlo, Int.min time s.s_dhi)

let in_row s ~time =
  let a', b' = window s ~time in
  a' <= b'

let compulsory_at s ~time = s.s_hi <= time && time <= s.s_lo + s.s_task.dur - 1

(* ---------------------------------------------------------------------- explanations *)

let cid_of what = function
  | Some id -> id
  | None ->
      invalid_arg
        (Printf.sprintf
           "Cumulative: %s has no constraint id. Every line this module names is a \
            ladder rung or a capacity row [make] posted; a [None] here means the \
            propagator and the .opb have drifted apart."
           what)

let cite c id = Explanation.term c (Explanation.model_row id)

(* [c] x the ladder chain `x_ge_j - x_ge_m >= 0`, j < m (gcc's [rung_summands]). *)
let rung_summands t ~c x ~from_ ~to_ =
  let rung u = cid_of "ladder rung" (Encoding.consistency_id t.enc x u) in
  (* At coefficient 1 the chain is a run of row citations, built as one (D-0275,
     [Explanation.cite_rows]); the same summands, as [combine] would store them. *)
  if c = 1 then Explanation.cite_rows rung from_ (to_ - 1)
  else List.map (fun u -> cite c (rung u)) (range from_ (to_ - 1))

(* [c] x `I_i >= 1` for a compulsory task, as far as the ladder takes it. Only a ROOT
   bound is walked onto the window by a chain; its leftover is then the bound itself,
   which [alo_cancels] removes, because a root contradiction must close to 0 >= 1.

   A bound a DECISION moved is LIFTED instead (Schutt et al.'s pointwise explanation): it
   is not walked onto the window and named at its current value; the window literal
   itself is left in the row and named in the reason, `s_i >= a_i'` and `s_i <= b_i'`,
   which is exactly what "compulsory at t" needs and no more. The measurement on
   2008_rcpsp that chose this is D-0096's addendum. *)
let alo_summands t s ~time =
  let c = s.s_task.res and a', b' = window s ~time in
  (if a' > s.s_dlo && s.s_lo_root then rung_summands t ~c s.s_name ~from_:a' ~to_:s.s_lo
   else [])
  @
  if b' < s.s_dhi && s.s_hi_root then
    rung_summands t ~c s.s_name ~from_:(s.s_hi + 1) ~to_:(b' + 1)
  else []

let alo_cancels s ~time =
  let c = s.s_task.res and a', b' = window s ~time in
  (if a' > s.s_dlo && s.s_lo > s.s_dlo && s.s_lo_root then
     [ Explanation.defining c (Lit.ge s.s_name s.s_lo) ]
   else [])
  @
  if b' < s.s_dhi && s.s_hi < s.s_dhi && s.s_hi_root then
    [ Explanation.defining c (Lit.le s.s_name s.s_hi) ]
  else []

(* [c] x the free `I_k >= 0` for a task the push does not lean on (gcc's
   [drop_summands]). *)
let drop_summands t s ~time =
  let c = s.s_task.res and a', b' = window s ~time in
  if a' > s.s_dlo && b' < s.s_dhi then rung_summands t ~c s.s_name ~from_:a' ~to_:(b' + 1)
  else if a' <= s.s_dlo && b' < s.s_dhi then
    [ Explanation.weaken [ (c, Lit.le s.s_name b') ] ]
  else if a' > s.s_dlo && b' >= s.s_dhi then
    [ Explanation.weaken [ (c, Lit.ge s.s_name a') ] ]
  else []

(* The row [cid] at [time] with every task of [free] CLEARED, as a summand: the row alone
   when nothing is to clear, else a sub-derivation of its own.  A free `I_k >= 0` is a
   ladder chain or a literal axiom and reads no bound of k, so the clearing is a
   consequence of the model alone and k is in no reason.  It sits ONE LEVEL DOWN because
   the reverse check of D-0026 (store.ml's [agreement_holds], which compares a reason's
   facts with its justification) asks the reason to name every variable weakened at the
   TOP level, which is right for a weakening that stands for a bound the pruning read and
   is not what these are.  The push ([prune_expl]) and the overload ([propagate]) both
   build it here. The overload used to write the clearing at the top level, which the
   check refused on test/models/cumulative_fixed_overload_edge_unsat.fzn while the proof
   verified (fixed by D-0231). *)
let cleared_row t ~cid ~time free =
  match List.concat_map (fun s -> drop_summands t s ~time) free with
  | [] -> cite 1 cid
  | drops -> Explanation.term 1 (Explanation.combine (cite 1 cid :: drops) 1)

(* D-0010's currency: gcc's [ladder_lift] restated in LINEAR size.

   The lift turns the single literal a push concludes into the ladder statement another
   propagator sums against: for a lower push to b, `sum_{k = dlo+1}^{b} y_ge_k >= w`
   with w = b - dlo (the leftover fact literals scaled alongside).  gcc builds it as w
   copies of the base plus, for every rung k beneath b, the whole chain k -> b: that is
   sum_k (b - k) = O(w^2) rung citations in ONE line.  MEASURED on 2008_rcpsp (starts of
   width ~160): 553 750 pol lines averaging 5.7 KB, 3.17 GB of the 3.37 GB proof.

   Here the units are walked down one rung at a time instead -- u_b = base,
   u_k = u_(k+1) + rung_k, which is `y_ge_k \/ leftovers >= 1` -- and summed once.  The
   statement is the same, and it is w short lines plus one of w terms: O(w).  [Justify]
   memoises by physical identity, so each u_k is written once although it is cited
   twice.  The upper lift is the mirror: u_(b+1) = base, u_(k+1) = u_k + rung_k is
   `~y_ge_(k+1) \/ leftovers >= 1`. *)
let rung_cite t x u = cite 1 (cid_of "ladder rung" (Encoding.consistency_id t.enc x u))

let ladder_lift t ~y ~lower ~bound base =
  let sum us = Explanation.combine (List.map (Explanation.term 1) us) 1 in
  let step prev u =
    Explanation.combine [ Explanation.term 1 prev; rung_cite t y.s_name u ] 1
  in
  if lower then
    let w = bound - y.s_dlo in
    if w < 2 then base
    else
      (* k = bound - 1 down to dlo + 1; u_k uses rung k (y_ge_(k+1) -> y_ge_k). *)
      let rec walk k prev acc =
        if k <= y.s_dlo then acc
        else
          let u = step prev k in
          walk (k - 1) u (u :: acc)
      in
      sum (base :: walk (bound - 1) base [])
  else
    let w = y.s_dhi - bound in
    if w < 2 then base
    else
      (* k = bound + 2 up to dhi; u_k uses rung k - 1 (y_ge_k -> y_ge_(k-1)). *)
      let rec walk k prev acc =
        if k > y.s_dhi then acc
        else
          let u = step prev (k - 1) in
          walk (k + 1) u (u :: acc)
      in
      sum (base :: walk (bound + 2) base [])

(* The push of [y] off [time]: [lower] is `y >= time + 1`, otherwise
   `y <= time - d_y`.  [halls] are the OTHER tasks compulsory at [time], [others] every
   remaining task of the row but [y]. *)
let prune_expl t ~row ~halls ~others ~y ~lower ~bound =
  let time = row.rt in
  let moves = if lower then bound <= y.s_hi else bound >= y.s_lo in
  Explanation.deferred (fun () ->
      let a', b' = window y ~time in
      let a = time - y.s_task.dur + 1 in
      let low_side = a' > y.s_dlo and high_side = b' < y.s_dhi in
      let want_low = lower || a - 1 < y.s_lo in
      let want_high = (not lower) || time + 1 > y.s_hi in
      (* The row with every non-compulsory, non-target task cleared ([cleared_row]):
         why those tasks are not in the pruning's reason (see [push]). *)
      let free = cleared_row t ~cid:row.cid ~time others in
      let counted =
        Explanation.combine
          (free
          :: List.concat_map (fun s -> alo_summands t s ~time @ alo_cancels s ~time) halls
          )
          y.s_task.res
      in
      let y_low =
        if low_side && want_low && y.s_lo_root then
          rung_summands t ~c:1 y.s_name ~from_:a' ~to_:y.s_lo
        else []
      in
      let y_high =
        if high_side && want_high && y.s_hi_root then
          rung_summands t ~c:1 y.s_name ~from_:(y.s_hi + 1) ~to_:(b' + 1)
        else []
      in
      let y_cancel =
        (if low_side && want_low && y.s_lo > y.s_dlo && y.s_lo_root then
           [ Explanation.defining 1 (Lit.ge y.s_name y.s_lo) ]
         else [])
        @
        if high_side && want_high && y.s_hi < y.s_dhi && y.s_hi_root then
          [ Explanation.defining 1 (Lit.le y.s_name y.s_hi) ]
        else []
      in
      let e =
        match y_low @ y_high @ y_cancel with
        | [] -> counted
        | rest -> Explanation.combine (Explanation.term 1 counted :: rest) 1
      in
      if moves then ladder_lift t ~y ~lower ~bound e else e)

(* The facts a push rests on: the window literals of every task COMPULSORY at the point
   and of the target ([side_facts]: lifted for a decision's bound, the bound itself for a
   root one) -- and nothing about the other tasks of the row, whose clearing reads no
   bound (see [prune_expl]'s [free]).  This is a departure from gcc, which names its whole
   scope, and it is measured: on 2008_rcpsp every trace line carried both bounds of all
   ~30 tasks, and the 1UIP nogoods resolved from them were correspondingly long.

   The facts of a bound's SUPPORT (the reason of the entry that set it) are not appended:
   nothing here cites a non-root bound by anything but its own literal, which stays in
   the row and is the fact named below. gcc.ml once appended them, for a [fact_summand]
   clause `l \/ ~facts(support)` that nothing called, and stopped in M7-T24 (D-0099).
   Appending them is also what made this module's first draft EXPONENTIAL: a time-table
   push rests on earlier pushes of the same instance, each reason copied its supports'
   reasons, and on a six-task unit-capacity scene (horizon 8) eleven search nodes took
   over five seconds before the copies were removed. *)
let side_facts s ~time ~low ~high =
  let a', b' = window s ~time in
  (if low && a' > s.s_dlo then
     [ Reason.at_least ~name:s.s_name ~decl:s.s_dlo (if s.s_lo_root then s.s_lo else a') ]
   else [])
  @
  if high && b' < s.s_dhi then
    [ Reason.at_most ~name:s.s_name ~decl:s.s_dhi (if s.s_hi_root then s.s_hi else b') ]
  else []

let push_facts ~time ~halls ~y ~lower =
  let a = time - y.s_task.dur + 1 in
  let want_low = lower || a - 1 < y.s_lo in
  let want_high = (not lower) || time + 1 > y.s_hi in
  side_facts y ~time ~low:want_low ~high:want_high
  @ List.concat_map (fun s -> side_facts s ~time ~low:true ~high:true) halls

(* ------------------------------------------------- the row of a push, for PB analysis

   D-0321. PB conflict analysis (lib/core/pb_analysis.ml) resolves ROWS, and asks the
   instance that made a pruning for the row the pruning rests on. This family has one row
   per time point, so the question names the pruning ([Propagator.row_query]) and the
   answer is read from the log [pass] keeps.

   WHICH ROW. Not the capacity row as the .opb holds it. In `>=` form that row is

     sum_i  r_i ~s_i_ge_(a_i')  +  r_i s_i_ge_(b_i' + 1)   >=   (sum_i r_i) - avail

   and a task the push does not lean on has BOTH its literals unfalsified, so it adds
   2 r_k to the row's slack where the ladder says it can add r_k at most (at least one of
   the two is true). The bare row therefore does not PB-propagate the push as soon as one
   such task is in it, the reduction's weakening pays r_k too much per task, and its
   postcondition fails: the same fact D-0096 measured for the `rup` of the trace line,
   seen from the analysis. What is handed over is the row the derivation of the push
   starts from, the capacity row with those tasks CLEARED ([drop_summands], a ladder
   chain or a literal axiom each, no bound read):

     sum_{i compulsory, and the target}  r_i ~s_i_ge_(a_i') + r_i s_i_ge_(b_i' + 1)
                                                        >=  C + r_j - avail

   Every literal of a compulsory task is false, the target's low literal is false, so
   the slack is avail - C, below r_j exactly when the propagator pushed. It is a row
   with a degree above 1 whenever more than one unit of resource is missing, which is
   what the analysis can keep and a clause cannot. The division by r_j, the last step of
   the propagator's own derivation, is NOT applied: reducing a reason is lib/core/
   reduce.ml's swappable component and it divides by the pivot's coefficient itself.

   THE PIVOT. The row holds one literal of the target's ladder, the one at the pushed
   bound. The analysis may resolve on another literal the same entry made true (a row
   over the whole ladder of the start, a precedence, holds one per value), so the
   target's literal is walked onto the pivot by r_j times the rungs between them, when
   the pivot is one the push implies. A pivot beyond the pushed bound (a bound settled
   past a hole, I-X9) is not implied by this row; the row is returned unwalked and the
   analysis falls back ([Pivot_not_in_reason]).

   The derivation cites the capacity row and ladder rungs and nothing else, so I-S4's
   discharge in pb_analysis.ml's header holds unchanged, and it is deferred: it is built
   when a row is learned from it. Nothing here reads a domain: the snapshots are the
   push's own (I-X6), and the store is asked for the trail's length and the entry's
   variable, to refuse a question about a pruning this instance did not record. *)

(* BAGUETTE_CUMULATIVE_ROW=cleared|raw|off|auto (D-0321). [cleared] is the row described
   above. [raw] hands the capacity row as the .opb holds it, and [off] no row (every
   conflict through this family is learned as a clause, the behaviour before D-0321).
   [auto] is [cleared] when the analysis asking is BAGUETTE_PB_ONLY's ([q_pb_only]) and
   [off] otherwise: D-0321 section 6 measured the row on the CDCL loop, where it passes
   D-0328's rule under BAGUETTE_PB_ONLY=on and does not on the clause path, so [auto] is
   the default. *)
type row_setting = Cleared | Raw | No_row | Auto

let row_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_CUMULATIVE_ROW" with
    | Some "cleared" -> Cleared
    | Some "raw" -> Raw
    | Some "auto" -> Auto
    | Some "off" -> No_row
    | None -> Auto
    | Some v ->
        Printf.eprintf "baguette: BAGUETTE_CUMULATIVE_ROW=%S is not a setting.\n%!" v;
        exit 2)

let log_push t pos record =
  let n = Array.length t.log.at in
  if pos >= n then (
    let grown = Array.make (Int.max 64 (2 * (pos + 1))) None in
    Array.blit t.log.at 0 grown 0 n;
    t.log.at <- grown);
  t.log.at.(pos) <- Some record

(* A conflict, recorded with the trail's length when it was reported. *)
let log_fail t store record = t.log.failed <- Some (Store.trail_length store, record)

(* The capacity row [cid] at [time] exactly as [make] posted it, in `>=` form: every
   task that may run there, the merge of repeated literals included. *)
let opb_row t ~cid ~time ~avail : Propagator.pb_row =
  let terms = ref [] and folded = ref 0 in
  Array.iter
    (fun tk ->
      match indicator_terms tk ~time with
      | None -> ()
      | Some (its, fold) ->
          folded := !folded + fold;
          terms := List.rev_append its !terms)
    t.tasks;
  {
    Propagator.r_terms = List.map (fun (c, l) -> (-c, l)) (merge_terms (List.rev !terms));
    r_degree = !folded - avail;
    r_cid = cid;
    r_base = None;
  }

let rung_row t x u : Propagator.pb_row =
  {
    Propagator.r_terms = [ (1, Lit.ge x u); (-1, Lit.ge x (u + 1)) ];
    r_degree = 0;
    r_cid = cid_of "ladder rung" (Encoding.consistency_id t.enc x u);
    r_base = None;
  }

let pb_row_of t store (q : Propagator.row_query) : Propagator.pb_row option =
  let moved v = Var.equal (Store.trail_entry store q.Propagator.q_at).Store.var v in
  let record =
    if q.Propagator.q_at < 0 then
      match t.log.failed with
      | Some (len, p) when len = Store.trail_length store -> Some p
      | _ -> None
    else if q.Propagator.q_at >= Array.length t.log.at then None
    else
      match t.log.at.(q.Propagator.q_at) with
      | Some (Tt p) when moved p.p_y.s_task.x -> Some (Tt p)
      | Some (Derived (Some v, _) as d) when moved v -> Some d
      | _ -> None
  in
  let setting =
    match !row_setting with
    | Auto -> if q.Propagator.q_pb_only then Cleared else No_row
    | s -> s
  in
  match (record, setting) with
  | None, _ | _, (No_row | Auto) | Some (Derived _), Raw -> None
  | Some (Derived (_, row)), Cleared -> row q.Propagator.q_pivot
  | Some (Tt p), Raw ->
      Some (opb_row t ~cid:p.p_row.cid ~time:p.p_row.rt ~avail:p.p_row.avail)
  | Some (Tt p), Cleared ->
      let time = p.p_row.rt and y = p.p_y in
      let r = y.s_task.res in
      (* The target's literal at the pushed bound, walked onto the pivot: the bound of
         the literal that replaces it, and the rungs between the two. *)
      let walk =
        match q.Propagator.q_pivot with
        | Some { Lit.v = Lit.Ge (x, k); positive }
          when q.Propagator.q_at >= 0 && String.equal x y.s_name ->
            if p.p_lower && positive && k > y.s_dlo && k <= time && time < y.s_dhi then
              Some (k, time + 1)
            else
              let a = time - y.s_task.dur + 1 in
              if (not p.p_lower) && (not positive) && a > y.s_dlo && k > a && k <= y.s_dhi
              then Some (a, k)
              else None
        | _ -> None
      in
      let kept = p.p_halls @ [ y ] in
      let terms = ref [] and folded = ref 0 in
      List.iter
        (fun s ->
          match indicator_terms s.s_task ~time with
          | None -> ()
          | Some (its, fold) ->
              folded := !folded + fold;
              let its =
                if s != y then its
                else
                  match walk with
                  | None -> its
                  | Some (from_, to_) ->
                      (* lower: -r ge(time+1) becomes -r ge(k); upper: r ge(a) becomes
                         r ge(k). In `<=` form, as [indicator_terms] gives them. *)
                      List.map
                        (fun (c, l) ->
                          if p.p_lower && c < 0 then (c, Lit.ge y.s_name from_)
                          else if (not p.p_lower) && c > 0 then (c, Lit.ge y.s_name to_)
                          else (c, l))
                        its
              in
              terms := List.rev_append its !terms)
        kept;
      let walk_rungs = match walk with None -> [] | Some (a, b) -> range a (b - 1) in
      let cleared s =
        let a', b' = window s ~time in
        if a' > s.s_dlo && b' < s.s_dhi then range a' b' else []
      in
      let premises =
        lazy
          (opb_row t ~cid:p.p_row.cid ~time ~avail:p.p_row.avail
          :: (List.concat_map
                (fun s -> List.map (rung_row t s.s_name) (cleared s))
                p.p_others
             @ List.map (rung_row t y.s_name) walk_rungs))
      in
      let expl =
        Explanation.deferred (fun () ->
            Explanation.combine
              (cite 1 p.p_row.cid
               :: List.concat_map (fun s -> drop_summands t s ~time) p.p_others
              @
              match walk with
              | None -> []
              | Some (a, b) -> rung_summands t ~c:r y.s_name ~from_:a ~to_:b)
              1)
      in
      Some
        {
          Propagator.r_terms =
            List.map (fun (c, l) -> (-c, l)) (merge_terms (List.rev !terms));
          r_degree = !folded - p.p_row.avail;
          r_cid = p.p_row.cid;
          r_base = Some { Propagator.b_expl = expl; b_premises = premises };
        }

(* --------------------------------------------------------------------- the sweep *)

exception Found of Store.conflict

(* One pass: the compulsory profile from a fresh snapshot, then for each task the first
   overloaded point of its earliest run (a lower push) or of its latest run (an upper
   push).  Returns whether a push landed.

   ONE SNAPSHOT, EVERY DEDUCTION (I-P6: a pass photographs the store once and makes
   every deduction that photograph licenses).  The snapshot and the profile are built
   once per pass and every task they overload is pushed before [loop] takes the next.
   Before M6-T19 (one pass per deduction instead of a restart per pruning) the pass
   restarted at the first push that landed, so a time point whose compulsory parts push
   k tasks cost k + 1 snapshots and k + 1 profiles.

   The snapshot is kept CURRENT INCREMENTALLY: a landed push refreshes ITS OWN task's
   snapshot and adds the growth of its compulsory part to the profile, at O(duration)
   instead of O(tasks + horizon).  Nothing else in the store has moved, this propagator
   being the only thing running, so that is exactly what a fresh snapshot and a rebuilt
   profile would show.  This is a choice about explanation quality, not soundness.  A
   push on a stale profile would be sound (I-P6: its facts are frozen bounds that still
   hold) but could land short of what the live profile allows, when a part an earlier
   push of this pass has grown is what overloads the later point; the next pass would
   then push the same task again, and the two entries chain into a longer 1UIP clause
   than the single push a fresh profile gives.  Measured on cumulative_sat /
   disjunctive_sat: 5 -> 7 and 15 -> 19 nodes with the stale version.  What still
   differs from a restart per push is the ORDER: the scan continues with the next task
   rather than starting over, so a task before the pushed one is re-examined in the next
   pass, not now.  Same fixpoint, same reasons per push. *)

(* D-0359, MEASUREMENT ONLY: every question PB conflict analysis asks this family (how often a
   reason of cumulative enters it, as its row or as the clause of its facts), whatever the
   setting, and how many rows were handed. One `diag: cumulative-rows` line at exit under
   BAGUETTE_DIAG=1; nothing in the solver reads them. *)
let rows_asked = ref 0
let rows_handed = ref 0

let () =
  match Sys.getenv_opt "BAGUETTE_DIAG" with
  | Some ("1" | "on") ->
      at_exit (fun () ->
          if !rows_asked > 0 then
            Printf.eprintf "diag: cumulative-rows asked=%d handed=%d\n%!" !rows_asked
              !rows_handed)
  | _ -> ()

let pb_row t store q =
  incr rows_asked;
  let r = pb_row_of t store q in
  if Option.is_some r then incr rows_handed;
  r

let pass t store =
  Propagator.count_pass ();
  let moved = ref false in
  let snaps = Array.map (snap_of store) t.tasks in
  let n_rows = Array.length t.rows in
  let profile = Array.make n_rows 0 in
  let add_part s sign =
    for time = s.s_hi to s.s_lo + s.s_task.dur - 1 do
      let i = time - t.t0 in
      if i >= 0 && i < n_rows then profile.(i) <- profile.(i) + (sign * s.s_task.res)
    done
  in
  Array.iter (fun s -> add_part s 1) snaps;
  let overloaded j time =
    match row_at t time with
    | None -> None
    | Some row ->
        let own = if compulsory_at j ~time then j.s_task.res else 0 in
        if profile.(time - t.t0) - own + j.s_task.res > row.avail then Some row else None
  in
  let push idx j row ~lower bound =
    let time = row.rt in
    let in_scope = List.filter (fun s -> in_row s ~time) (Array.to_list snaps) in
    let others_of = List.filter (fun s -> s.s_task != j.s_task) in_scope in
    let halls, others = List.partition (fun s -> compulsory_at s ~time) others_of in
    let why =
      Reason.because
        ~concludes:
          (Some
             (if lower then Reason.at_least ~name:j.s_name ~decl:j.s_dlo bound
              else Reason.at_most ~name:j.s_name ~decl:j.s_dhi bound))
        (push_facts ~time ~halls ~y:j ~lower)
        (prune_expl t ~row ~halls ~others ~y:j ~lower ~bound)
    in
    let record =
      { p_row = row; p_halls = halls; p_others = others; p_y = j; p_lower = lower }
    in
    let empties = if lower then bound > j.s_hi else bound < j.s_lo in
    if empties then (
      log_fail t store (Tt record);
      (* OVERLOAD, reported WITH its facts so that 1UIP learning has a reason to
         resolve from, and under [deriving_ahead] so that [Trace.conflict_line] writes
         the derivation ahead of `rup ~facts >= 1` (store.ml's [c_ahead]). The push
         that would empty the domain derives exactly that clause. *)
      raise
        (Found
           (Store.deriving_ahead store (fun () ->
                Store.conflict store
                  (Reason.because ~concludes:None
                     (Reason.facts why.Reason.reason)
                     why.Reason.justification)))));
    let prune () =
      if lower then Store.set_lo store j.s_task.x bound why
      else Store.set_hi store j.s_task.x bound why
    in
    match Store.deriving_ahead store prune with
    | Store.Conflict c -> raise (Found c)
    | Store.Changed ->
        Propagator.count_deduction ();
        moved := true;
        log_push t (Store.trail_length store - 1) (Tt record);
        (* The incremental refresh the header describes: [j]'s snapshot and its share of
           the profile, nothing else. *)
        add_part snaps.(idx) (-1);
        snaps.(idx) <- snap_of store j.s_task;
        add_part snaps.(idx) 1
    | Store.Unchanged -> ()
  in
  (* The first overloaded point of the [n] times [a], [a + step], ..., scanned in that
     order and generated rather than listed, so no list is built per task and direction
     on every pass. The loop visits the same times in the same order, and stops at the
     same one, as the list it replaced ([range], and [List.rev] of it for the lower
     push). That was item E8 of the complexity inventory, done in the first batch of the
     complexity pass (D-0142). *)
  let first_overloaded j a step n =
    let rec go k =
      if k >= n then None
      else
        let time = a + (step * k) in
        match overloaded j time with Some row -> Some (time, row) | None -> go (k + 1)
    in
    go 0
  in
  for idx = 0 to Array.length snaps - 1 do
    (* The LATEST overloaded point of the earliest run gives the strongest lower push,
       the EARLIEST of the latest run the strongest upper one; one push per direction
       per task, since any later point of the same run would push weaker on the same
       bound. [j] is re-read between the two because a landed lower push refreshed it. *)
    let j = snaps.(idx) in
    let d = j.s_task.dur in
    (* --time-limit inside the run (D-0278): the task's two scans, polled before either
       pushes (the previous task's pushes are whole). *)
    Baguette_proof.Deadline.poll (1 + (2 * Int.max 0 d));
    (match first_overloaded j (j.s_lo + d - 1) (-1) (Int.max 0 d) with
    | Some (time, row) -> push idx j row ~lower:true (time + 1)
    | None -> ());
    let j = snaps.(idx) in
    match first_overloaded j j.s_hi 1 (Int.max 0 d) with
    | Some (time, row) -> push idx j row ~lower:false (time - d)
    | None -> ()
  done;
  !moved

let rec loop t store = if pass t store then loop t store

let propagate t store =
  match t.ground with
  | Some cid ->
      Propagator.Conflict
        (Store.conflict store
           (Reason.because ~concludes:None Reason.none
              (Explanation.combine [ cite 1 cid ] 1)))
  | None -> (
      match t.overload with
      | Some (cid, time) ->
          let snaps = Array.to_list (Array.map (snap_of store) t.tasks) in
          let free = List.filter (fun s -> in_row s ~time) snaps in
          Propagator.Conflict
            (Store.conflict store
               (Reason.because ~concludes:None Reason.none
                  (Explanation.combine [ cleared_row t ~cid ~time free ] 1)))
      | None -> (
          try
            loop t store;
            Propagator.Fixpoint
          with Found c -> Propagator.Conflict c))
