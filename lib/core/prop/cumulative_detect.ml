(* The DETECTION of cumulative's energy rules (lib/core/prop/cumulative_energy.ml): which
   windows are overloaded, and for edge-finding which window each task is tested against.
   Only the detection. It proves nothing and prunes nothing: cumulative_energy.ml computes
   the derivation's own number for each window this module names and acts on that number
   alone (its header, "the propagator acts on X"). Governed by docs/SPEC.md 3.2 and 3.3
   through that module. M25-gap-T3 continued, D-0340.

   Two implementations, BAGUETTE_CUMULATIVE_DETECT=scan|tree|check, that must name THE
   SAME windows in the same order, so the prunings, the explanations and the proof are
   byte-identical whichever runs:

     scan   the plain quadratic detection of D-0322 (Vilim's time-table edge-finding
            count, CPAIOR 2011, which is quadratic in the paper too): for each end U,
            every start L, O(n^2) a pass;
     tree   the same answers by a Theta-tree with gray tasks (Vilim, CP 2009, and
            Wolf and Schrader's overload checking), adapted here to the time-table
            profile and to a supply that varies with time. O(n log n) a pass, plus
            O(log n) for each (task, end) pair where the task is shorter than its
            distance to the end (below), plus O(n) for each end at which a window is
            overloaded (a conflict is near: the scan of that end is run as it was);
     check  both, compared, and a failure on any difference (a measurement and a test
            mode, never a default).

   ---------------------------------------------------------------------------
   Why a Theta-tree applies to the time-table count
   ---------------------------------------------------------------------------

   The scan's slack of a window [L, U) is

     supplied(L, U) - e(L, U) - profiled(L, U)

   where e(L, U) is the FREE energy (the part the compulsory profile does not hold) of
   the tasks contained in the window, and supplied and profiled are differences of two
   prefix sums. So, with B(t) = supply prefix(t) - profile prefix(t),

     slack(L, U) = B(U) - B(L) - e(L, U)

   and the least slack over the starts L of an end U is B(U) minus the ENVELOPE
   max over L of (B(L) + e(L, U)): Vilim's energy envelope with B(L) where the classic
   one has C L. The combination rule of the envelope never assumed C L to be linear,
   only that a leaf's value is its start's term plus the energy at or after it, so the
   tree computes it in O(log n) an update. The scan considers a window only when e > 0
   (otherwise its slack is "none"); the tree keeps two envelopes, one over windows with
   positive energy and one over all, to say the same thing.

   Edge-finding asks, for a task j that is not contained in the window (lct_j > U) and
   starts before U, whether its part `more` that must lie in [est_j, U) exceeds the least
   slack over the windows that start at or before est_j. That is the Theta-Lambda tree's
   question with j as a GRAY task at its start's leaf, energy r_j more. Two facts make it
   exact:

   - the scan's `more` subtracts the part of j's compulsory part inside [best_l, U), and
     that part does not depend on best_l: best_l <= est_j <= lst_j, where the compulsory
     part starts. So `more` depends on j and U only;
   - for U >= ect_j it is j's free energy, a constant, which is what a gray leaf holds.
     For est_j < U < ect_j it is r_j (min(U, lst_j) - est_j), which varies with U: those
     pairs (PHASE 2) are tested one by one, each a prefix query of the tree, O(log n).
     Their number is the number of ends that fall inside a task's own run from its
     earliest start, small when tasks are short against the horizon.

   The scan keeps, for each task, the candidate of the LATEST end (lower side) or the
   EARLIEST start (upper side), with the window of least slack at the first start that
   reaches it. The tree sweeps the ends DOWNWARDS, so the first end at which a task
   qualifies is the scan's; it then leaves the tree. The window's start is the leftmost
   leaf of greatest envelope among those at or before est_j, which is the scan's first
   start of least slack. The upper side is the lower side on the mirrored instance
   (t -> -t), checked term by term in D-0340. The overloads are found in the scan's order
   because, for an end whose least slack is negative, the scan of that end is run as it
   was, starts descending; the ends are swept upwards, as the scan does. The deadline is
   polled with the same units at the same points.

   What the tree costs in clarity: three envelopes per node and a descent to find the
   gray task responsible, against two loops. The scan stays, as the specification the
   check mode compares to. *)

type input = {
  n : int;
  est : int array;
  lct : int array;
  lst : int array; (* latest start: where the compulsory part starts *)
  dur : int array;
  res : int array;
  free : int array; (* r (d - compulsory length), never negative *)
  b : int -> int; (* B(t), defined above *)
}

type candidate = { c_wl : int; c_wu : int; c_j : int }
type kind = Scan | Tree | Check

let kind =
  match Sys.getenv_opt "BAGUETTE_CUMULATIVE_DETECT" with
  | None | Some "scan" -> Scan
  | Some "tree" -> Tree
  | Some "check" -> Check
  | Some v ->
      Printf.eprintf "baguette: BAGUETTE_CUMULATIVE_DETECT=%S is not a setting.\n%!" v;
      exit 2

(* MEASUREMENT ONLY (BAGUETTE_DIAG=1): the passes, the tasks summed over them, the
   phase-2 pair tests, the ends scanned for an overload, and the processor time of the
   detection (two [Sys.time] reads a pass, under BAGUETTE_DIAG=1 only). *)
let diag = Sys.getenv_opt "BAGUETTE_DIAG" = Some "1"
let t_det = ref 0.

let n_det = ref 0
and n_tasks = ref 0
and n_pairs = ref 0
and n_rescan = ref 0

let () =
  at_exit (fun () ->
      if Sys.getenv_opt "BAGUETTE_DIAG" = Some "1" && !n_det > 0 then
        Printf.eprintf
          "diag: cumulative-detect passes=%d tasks=%d pairs=%d rescans=%d seconds=%.3f\n\
           %!"
          !n_det !n_tasks !n_pairs !n_rescan !t_det)

(* ------------------------------------------------------------------- the scan *)

(* D-0322's detection, moved here from cumulative_energy.ml's [pass] with B(U) - B(L)
   for supplied - profiled (the same integers). *)
let scan inp ~ef ~poll ~overload =
  let n = inp.n in
  let est i = Array.unsafe_get inp.est i and lct i = Array.unsafe_get inp.lct i in
  let free_energy i = Array.unsafe_get inp.free i in
  let comp_lo i = inp.lst.(i) and comp_hi i = inp.est.(i) + inp.dur.(i) in
  let comp_in j l u = Int.max 0 (Int.min (comp_hi j) u - Int.max (comp_lo j) l) in
  let b = inp.b in
  let by_est = Array.init n Fun.id and by_lct = Array.init n Fun.id in
  Array.sort (fun a b -> compare (est a) (est b)) by_est;
  Array.sort (fun a b -> compare (lct a) (lct b)) by_lct;
  let lower = Array.make n None and upper = Array.make n None in
  let slack = Array.make n max_int in
  let last_u = ref min_int in
  Array.iter
    (fun iu ->
      let wu = lct iu in
      if wu <> !last_u then (
        last_u := wu;
        poll n;
        let e = ref 0 in
        for k = n - 1 downto 0 do
          let i = by_est.(k) in
          let wl = est i in
          if lct i <= wu then e := !e + free_energy i;
          slack.(k) <- max_int;
          if (k = 0 || est by_est.(k - 1) <> wl) && wl < wu && !e > 0 then (
            let sl = b wu - b wl - !e in
            if sl < 0 then overload wl wu;
            slack.(k) <- sl)
        done;
        if ef then
          let best = ref max_int and best_l = ref 0 in
          let k = ref 0 in
          while !k < n do
            let wl = est by_est.(!k) in
            if slack.(!k) < !best then (
              best := slack.(!k);
              best_l := wl);
            let g = ref !k in
            while !g < n && est by_est.(!g) = wl do
              let j = by_est.(!g) in
              (if !best < max_int && lct j > wu && wl < wu then
                 let more = Int.min inp.dur.(j) (wu - wl) - comp_in j !best_l wu in
                 if inp.res.(j) * more > !best then
                   match lower.(j) with
                   | Some c when c.c_wu >= wu -> ()
                   | _ -> lower.(j) <- Some { c_wl = !best_l; c_wu = wu; c_j = j });
              incr g
            done;
            k := !g
          done))
    by_lct;
  (if ef then
     let last_l = ref min_int in
     Array.iter
       (fun il ->
         let wl = est il in
         if wl <> !last_l then (
           last_l := wl;
           poll n;
           let e = ref 0 in
           for k = 0 to n - 1 do
             let i = by_lct.(k) in
             let wu = lct i in
             if est i >= wl then e := !e + free_energy i;
             slack.(k) <- max_int;
             if (k = n - 1 || lct by_lct.(k + 1) <> wu) && wl < wu && !e > 0 then
               slack.(k) <- b wu - b wl - !e
           done;
           let best = ref max_int and best_u = ref 0 in
           let k = ref (n - 1) in
           while !k >= 0 do
             let wu = lct by_lct.(!k) in
             if slack.(!k) < !best then (
               best := slack.(!k);
               best_u := wu);
             let g = ref !k in
             while !g >= 0 && lct by_lct.(!g) = wu do
               let j = by_lct.(!g) in
               (if !best < max_int && est j < wl && wl < wu then
                  let more = Int.min inp.dur.(j) (wu - wl) - comp_in j wl !best_u in
                  if inp.res.(j) * more > !best then
                    match upper.(j) with
                    | Some c when c.c_wl <= wl -> ()
                    | _ -> upper.(j) <- Some { c_wl = wl; c_wu = !best_u; c_j = j });
               decr g
             done;
             k := !g
           done))
       by_est);
  (lower, upper)

(* ------------------------------------------------------------------- the tree *)

(* "No window": far enough from min_int that a sum of two never wraps. *)
let neg = min_int / 4
let add a c = if a <= neg || c <= neg then neg else a + c

(* An array-backed complete binary tree over the tasks sorted by earliest start (one
   leaf a task; padding leaves hold no window). Per node, over the leaves L under it,
   with e(L) the white energy from L to the node's last leaf:

     e      white energy of the node
     envz   max B(L) + e(L)                       every window
     env    max B(L) + e(L), e(L) > 0             the scan's windows
     el     e + the largest gray energy           (neg without a gray task)
     envlz  max B(L) + e(L) + w_j, j gray at or after L
     envl   the same with e(L) > 0

   A node's values from its children's, r the right child:

     envz  = max(envz_r, envz_l + e_r)
     env   = max(env_r, (e_r > 0 ? envz_l : env_l) + e_r)
     el    = max(el_l + e_r, e_l + el_r)
     envlz = max(envlz_r, envz_l + el_r, envlz_l + e_r)
     envl  = max(envl_r, (e_r > 0 ? envz_l : env_l) + el_r, (e_r > 0 ? envlz_l : envl_l) + e_r) *)
type tree = {
  size : int;
  e : int array;
  envz : int array;
  env : int array;
  el : int array;
  envlz : int array;
  envl : int array;
}

let make_tree n =
  let size = ref 1 in
  while !size < n do
    size := 2 * !size
  done;
  let m = 2 * !size in
  {
    size = !size;
    e = Array.make m 0;
    envz = Array.make m neg;
    env = Array.make m neg;
    el = Array.make m neg;
    envlz = Array.make m neg;
    envl = Array.make m neg;
  }

let pull t v =
  let l = 2 * v and r = (2 * v) + 1 in
  let er = t.e.(r) in
  t.e.(v) <- t.e.(l) + er;
  t.envz.(v) <- Int.max t.envz.(r) (add t.envz.(l) er);
  let lz = if er > 0 then t.envz.(l) else t.env.(l) in
  t.env.(v) <- Int.max t.env.(r) (add lz er);
  t.el.(v) <- Int.max (add t.el.(l) er) (add t.e.(l) t.el.(r));
  t.envlz.(v) <-
    Int.max t.envlz.(r) (Int.max (add t.envz.(l) t.el.(r)) (add t.envlz.(l) er));
  let llz = if er > 0 then t.envlz.(l) else t.envl.(l) in
  t.envl.(v) <- Int.max t.envl.(r) (Int.max (add lz t.el.(r)) (add llz er))

let rebuild t =
  for v = t.size - 1 downto 1 do
    pull t v
  done

let rec up t v =
  if v >= 1 then (
    pull t v;
    up t (v / 2))

(* A leaf's three states: white with free energy [f], gray with energy [w], or off (a
   start of windows, no energy). [bl] is B at the leaf's start. *)
let leaf_white t p ~bl f =
  let v = t.size + p in
  t.e.(v) <- f;
  t.envz.(v) <- bl + f;
  t.env.(v) <- (if f > 0 then bl + f else neg);
  t.el.(v) <- neg;
  t.envlz.(v) <- neg;
  t.envl.(v) <- neg

let leaf_gray t p ~bl w =
  let v = t.size + p in
  t.e.(v) <- 0;
  t.envz.(v) <- bl;
  t.env.(v) <- neg;
  t.el.(v) <- w;
  t.envlz.(v) <- bl + w;
  t.envl.(v) <- neg

let leaf_off t p ~bl =
  let v = t.size + p in
  t.e.(v) <- 0;
  t.envz.(v) <- bl;
  t.env.(v) <- neg;
  t.el.(v) <- neg;
  t.envlz.(v) <- neg;
  t.envl.(v) <- neg

(* The gray leaf that realises [envl] ([pos]) or [envlz] at node [v]. *)
let rec find_env t v ~pos =
  if v >= t.size then v - t.size
  else
    let l = 2 * v and r = (2 * v) + 1 in
    let er = t.e.(r) in
    let target = if pos then t.envl.(v) else t.envlz.(v) in
    let rv = if pos then t.envl.(r) else t.envlz.(r) in
    if rv = target then find_env t r ~pos
    else
      let lz = if pos && er <= 0 then t.env.(l) else t.envz.(l) in
      if add lz t.el.(r) = target then find_el t r else find_env t l ~pos:(pos && er <= 0)

and find_el t v =
  if v >= t.size then v - t.size
  else
    let l = 2 * v and r = (2 * v) + 1 in
    if add t.el.(l) t.e.(r) = t.el.(v) then find_el t l else find_el t r

(* The greatest B(L) + e(L) over the leaves 0..p with e(L) > 0 (e(L) counts every white
   leaf from L to the LAST leaf, p bounds the start only), and the leftmost leaf that
   reaches it; (neg, -1) if there is none. *)
let prefix t p =
  let best = ref neg and node = ref (-1) and right = ref 0 in
  let rec go v lo hi eright =
    if hi <= p then (
      let value = add (if eright > 0 then t.envz.(v) else t.env.(v)) eright in
      if value > !best then (
        best := value;
        node := v;
        right := eright))
    else if lo <= p then (
      let mid = (lo + hi) / 2 in
      go (2 * v) lo mid (eright + t.e.((2 * v) + 1));
      go ((2 * v) + 1) (mid + 1) hi eright)
  in
  go 1 0 (t.size - 1) 0;
  if !node < 0 then (neg, -1)
  else
    let rec down v eright =
      if v >= t.size then v - t.size
      else
        let l = 2 * v and r = (2 * v) + 1 in
        let el_ = eright + t.e.(r) in
        let lv = add (if el_ > 0 then t.envz.(l) else t.env.(l)) el_ in
        if lv = !best then down l el_ else down r eright
    in
    (!best, down !node !right)

(* The tasks by earliest start, each one's leaf, and the last leaf of its start. *)
let order inp =
  let n = inp.n in
  let by_est = Array.init n Fun.id in
  Array.sort (fun a c -> compare inp.est.(a) inp.est.(c)) by_est;
  let pos = Array.make n 0 in
  Array.iteri (fun p i -> pos.(i) <- p) by_est;
  let last = Array.make n 0 in
  let p = ref (n - 1) in
  while !p >= 0 do
    let s = inp.est.(by_est.(!p)) in
    let q = ref !p in
    while !q >= 0 && inp.est.(by_est.(!q)) = s do
      last.(by_est.(!q)) <- !p;
      decr q
    done;
    p := !q
  done;
  (by_est, pos, last)

let by_lct inp =
  let a = Array.init inp.n Fun.id in
  Array.sort (fun x y -> compare inp.lct.(x) inp.lct.(y)) a;
  a

(* The overloads, in the scan's order: the ends upwards, and for an end whose least
   slack is negative, the scan of that end, starts downwards. *)
let overload_sweep inp ~by_est ~pos ~poll ~overload =
  let n = inp.n in
  let t = make_tree n in
  for p = 0 to n - 1 do
    leaf_off t p ~bl:(inp.b inp.est.(by_est.(p)))
  done;
  rebuild t;
  let bl = by_lct inp in
  let k = ref 0 in
  while !k < n do
    let wu = inp.lct.(bl.(!k)) in
    while !k < n && inp.lct.(bl.(!k)) = wu do
      let i = bl.(!k) in
      let p = pos.(i) in
      leaf_white t p ~bl:(inp.b inp.est.(i)) inp.free.(i);
      up t ((t.size + p) / 2);
      incr k
    done;
    poll n;
    if t.env.(1) > inp.b wu then (
      incr n_rescan;
      let e = ref 0 in
      for k = n - 1 downto 0 do
        let i = by_est.(k) in
        let wl = inp.est.(i) in
        if inp.lct.(i) <= wu then e := !e + inp.free.(i);
        if (k = 0 || inp.est.(by_est.(k - 1)) <> wl) && wl < wu && !e > 0 then
          if inp.b wu - inp.b wl - !e < 0 then overload wl wu
      done)
  done

type state = White | Gray | Phase2 | Done

(* The lower side of edge-finding: for each task, the latest end U at which it
   qualifies, and the start of least slack; [record j l u]. *)
let lower_sweep inp ~poll ~record =
  let n = inp.n in
  let by_est, pos, last = order inp in
  let t = make_tree n in
  let bl i = inp.b inp.est.(i) in
  for p = 0 to n - 1 do
    let i = by_est.(p) in
    leaf_white t p ~bl:(bl i) inp.free.(i)
  done;
  rebuild t;
  let state = Array.make n White in
  (* a gray task's energy is constant from [thr] up *)
  let thr i = Int.max (inp.est.(i) + inp.dur.(i)) (inp.est.(i) + 1) in
  let by_thr = Array.init n Fun.id in
  Array.sort (fun a c -> compare (thr c) (thr a)) by_thr;
  let q = ref 0 in
  let bl_ = by_lct inp in
  let k = ref (n - 1) in
  let phase2 = ref [] in
  let set_off i =
    leaf_off t pos.(i) ~bl:(bl i);
    up t ((t.size + pos.(i)) / 2)
  in
  let found i u =
    state.(i) <- Done;
    let _, leaf = prefix t last.(i) in
    record i inp.est.(by_est.(leaf)) u
  in
  while !k >= 0 do
    let u = inp.lct.(bl_.(!k)) in
    poll n;
    (* demote gray tasks whose energy is no longer constant *)
    while !q < n && thr by_thr.(!q) > u do
      let i = by_thr.(!q) in
      if state.(i) = Gray then (
        set_off i;
        if inp.est.(i) < u then (
          state.(i) <- Phase2;
          phase2 := i :: !phase2)
        else state.(i) <- Done);
      incr q
    done;
    (* phase 1: the gray tasks the envelope says qualify *)
    while t.envl.(1) > inp.b u do
      let p = find_env t 1 ~pos:true in
      let i = by_est.(p) in
      set_off i;
      found i u
    done;
    (* phase 2: one prefix query a pair *)
    phase2 :=
      List.filter
        (fun i ->
          if state.(i) <> Phase2 then false
          else if inp.est.(i) >= u then (
            state.(i) <- Done;
            false)
          else (
            incr n_pairs;
            let w = inp.res.(i) * (Int.min u inp.lst.(i) - inp.est.(i)) in
            let v, _ = prefix t last.(i) in
            if v > neg && v + w > inp.b u then (
              found i u;
              false)
            else true))
        !phase2;
    (* step to the next end down: the tasks of this end become gray *)
    let k0 = !k in
    while !k >= 0 && inp.lct.(bl_.(!k)) = u do
      decr k
    done;
    if !k >= 0 then
      let u' = inp.lct.(bl_.(!k)) in
      for m = k0 downto !k + 1 do
        let i = bl_.(m) in
        if state.(i) = White then
          if u' >= thr i then (
            state.(i) <- Gray;
            leaf_gray t pos.(i) ~bl:(bl i) inp.free.(i);
            up t ((t.size + pos.(i)) / 2))
          else (
            set_off i;
            if inp.est.(i) < u' then (
              state.(i) <- Phase2;
              phase2 := i :: !phase2)
            else state.(i) <- Done)
      done
  done

(* t -> -t: a task [s, s + d) becomes [-s - d, -s), so est' = -lct, lct' = -est,
   lst' = -ect, and B'(x) = -B(-x) keeps every slack. *)
let mirror inp =
  {
    inp with
    est = Array.map (fun x -> -x) inp.lct;
    lct = Array.map (fun x -> -x) inp.est;
    lst = Array.init inp.n (fun i -> -(inp.est.(i) + inp.dur.(i)));
    b = (fun x -> -inp.b (-x));
  }

let tree inp ~ef ~poll ~overload =
  let n = inp.n in
  let lower = Array.make n None and upper = Array.make n None in
  if n > 0 then (
    let by_est, pos, _ = order inp in
    overload_sweep inp ~by_est ~pos ~poll ~overload;
    if ef then (
      lower_sweep inp
        ~poll:(fun _ -> ())
        ~record:(fun j l u -> lower.(j) <- Some { c_wl = l; c_wu = u; c_j = j });
      lower_sweep (mirror inp) ~poll ~record:(fun j l' u' ->
          upper.(j) <- Some { c_wl = -u'; c_wu = -l'; c_j = j })));
  (lower, upper)

(* ------------------------------------------------------------------ the entry *)

let show inp =
  String.concat " "
    (List.init inp.n (fun i ->
         Printf.sprintf "[est %d lct %d lst %d d %d r %d f %d]" inp.est.(i) inp.lct.(i)
           inp.lst.(i) inp.dur.(i) inp.res.(i) inp.free.(i)))

(* Under BAGUETTE_DIAG=1, the detection's own time: the overload callback (a derivation,
   cumulative_energy.ml's) is timed apart and left out. *)
let timed run ~overload =
  if diag then (
    let excl = ref 0. in
    let overload l u =
      let t0 = Sys.time () in
      Fun.protect
        ~finally:(fun () -> excl := !excl +. (Sys.time () -. t0))
        (fun () -> overload l u)
    in
    let t0 = Sys.time () in
    let stop () = t_det := !t_det +. (Sys.time () -. t0) -. !excl in
    match run ~overload with
    | r ->
        stop ();
        r
    | exception x ->
        stop ();
        raise x)
  else run ~overload

let detect inp ~ef ~poll ~overload =
  incr n_det;
  n_tasks := !n_tasks + inp.n;
  match kind with
  | Scan -> timed (scan inp ~ef ~poll) ~overload
  | Tree -> timed (tree inp ~ef ~poll) ~overload
  | Check ->
      let calls_s = ref [] and calls_t = ref [] in
      let rs =
        scan inp ~ef
          ~poll:(fun _ -> ())
          ~overload:(fun l u -> calls_s := (l, u) :: !calls_s)
      in
      let rt =
        tree inp ~ef
          ~poll:(fun _ -> ())
          ~overload:(fun l u -> calls_t := (l, u) :: !calls_t)
      in
      if rs <> rt || !calls_s <> !calls_t then (
        Printf.eprintf
          "baguette: BAGUETTE_CUMULATIVE_DETECT=check: tree <> scan on %s\n%!" (show inp);
        exit 3);
      scan inp ~ef ~poll ~overload
