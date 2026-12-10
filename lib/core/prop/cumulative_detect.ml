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
     auto   the tree from [auto_from] tasks up, the scan below (both are the same
            answers, so the choice is speed only). THE DEFAULT since D-0340;
     check  both, compared, and a failure on any difference, then the scan (a
            measurement and a test mode, never a default). Under BAGUETTE_DEBUG=1 the
            same comparison runs before every pass the tree serves.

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
type kind = Scan | Tree | Auto | Check

let kind =
  match Sys.getenv_opt "BAGUETTE_CUMULATIVE_DETECT" with
  | Some "scan" -> Scan
  | Some "tree" -> Tree
  | None | Some "auto" -> Auto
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

(* Buffers reused from pass to pass, so that a pass allocates nothing the size of the
   tree: a fresh tree each pass went straight to the major heap and cost more in the
   collector than the tree saved (D-0340, the first measurement). The detection is not
   reentrant (one pass at a time, and it calls nothing that detects), so one set is
   enough. [buf k n] is the k-th buffer, at least [n] long; past what a pass writes it is
   stale and never read. *)
let pool = Array.make 24 [||]

let buf k n =
  if Array.length pool.(k) < n then
    pool.(k) <- Array.make (Int.max n (2 * Array.length pool.(k))) 0;
  pool.(k)

(* The tree, one array: node v's six values at 6v .. 6v + 5, leaves at [size] ..
   [2 size - 1], one leaf a task in order of earliest start, padding leaves holding no
   window. Over the leaves L under a node, with e(L) the white energy from L to the
   node's last leaf:

     +0 e      white energy of the node
     +1 envz   max B(L) + e(L)                       every window
     +2 env    max B(L) + e(L), e(L) > 0             the scan's windows
     +3 el     e + the largest gray energy           (neg without a gray task)
     +4 envlz  max B(L) + e(L) + w_j, j gray at or after L
     +5 envl   the same with e(L) > 0

   A node's values from its children's, r the right child:

     envz  = max(envz_r, envz_l + e_r)
     env   = max(env_r, (e_r > 0 ? envz_l : env_l) + e_r)
     el    = max(el_l + e_r, e_l + el_r)
     envlz = max(envlz_r, envz_l + el_r, envlz_l + e_r)
     envl  = max(envl_r, (e_r > 0 ? envz_l : env_l) + el_r, (e_r > 0 ? envlz_l : envl_l) + e_r) *)
let pull nd v =
  let o = 6 * v and l = 12 * v in
  let r = l + 6 in
  let er = nd.(r) in
  let lz = if er > 0 then nd.(l + 1) else nd.(l + 2) in
  let llz = if er > 0 then nd.(l + 4) else nd.(l + 5) in
  nd.(o) <- nd.(l) + er;
  nd.(o + 1) <- Int.max nd.(r + 1) (add nd.(l + 1) er);
  nd.(o + 2) <- Int.max nd.(r + 2) (add lz er);
  nd.(o + 3) <- Int.max (add nd.(l + 3) er) (add nd.(l) nd.(r + 3));
  nd.(o + 4) <-
    Int.max nd.(r + 4) (Int.max (add nd.(l + 1) nd.(r + 3)) (add nd.(l + 4) er));
  nd.(o + 5) <- Int.max nd.(r + 5) (Int.max (add lz nd.(r + 3)) (add llz er))

let rec up nd v =
  if v >= 1 then (
    pull nd v;
    up nd (v / 2))

(* A leaf's states: white with free energy [f], gray with energy [w], off (a start of
   windows, no energy), or padding (no window). [bl] is B at the leaf's start. *)
let set nd size p e envz env el envlz envl =
  let o = 6 * (size + p) in
  nd.(o) <- e;
  nd.(o + 1) <- envz;
  nd.(o + 2) <- env;
  nd.(o + 3) <- el;
  nd.(o + 4) <- envlz;
  nd.(o + 5) <- envl

let white nd size p ~bl f =
  set nd size p f (bl + f) (if f > 0 then bl + f else neg) neg neg neg

let gray nd size p ~bl w = set nd size p 0 bl neg w (bl + w) neg
let off nd size p ~bl = set nd size p 0 bl neg neg neg neg

(* The gray leaf that realises envl ([pos]) or envlz at node [v]. *)
let rec find_env nd size v ~pos =
  if v >= size then v - size
  else
    let o = 6 * v and l = 12 * v in
    let r = l + 6 in
    let er = nd.(r) in
    let target = if pos then nd.(o + 5) else nd.(o + 4) in
    let rv = if pos then nd.(r + 5) else nd.(r + 4) in
    if rv = target then find_env nd size ((2 * v) + 1) ~pos
    else
      let lz = if pos && er <= 0 then nd.(l + 2) else nd.(l + 1) in
      if add lz nd.(r + 3) = target then find_el nd size ((2 * v) + 1)
      else find_env nd size (2 * v) ~pos:(pos && er <= 0)

and find_el nd size v =
  if v >= size then v - size
  else
    let o = 6 * v and l = 12 * v in
    if add nd.(l + 3) nd.(l + 6) = nd.(o + 3) then find_el nd size (2 * v)
    else find_el nd size ((2 * v) + 1)

(* The greatest B(L) + e(L) over the leaves 0..p with e(L) > 0 (e(L) counts every white
   leaf from L to the LAST leaf; p bounds the start only), and the leftmost leaf that
   reaches it; (neg, -1) if there is none. *)
let prefix nd size p =
  let best = ref neg and node = ref (-1) and right = ref 0 in
  let rec go v lo hi eright =
    if hi <= p then (
      let value =
        add (if eright > 0 then nd.((6 * v) + 1) else nd.((6 * v) + 2)) eright
      in
      if value > !best then (
        best := value;
        node := v;
        right := eright))
    else if lo <= p then (
      let mid = (lo + hi) / 2 in
      go (2 * v) lo mid (eright + nd.(6 * ((2 * v) + 1)));
      go ((2 * v) + 1) (mid + 1) hi eright)
  in
  go 1 0 (size - 1) 0;
  if !node < 0 then (neg, -1)
  else
    let rec down v eright =
      if v >= size then v - size
      else
        let l = 12 * v in
        let el_ = eright + nd.(l + 6) in
        let lv = add (if el_ > 0 then nd.(l + 1) else nd.(l + 2)) el_ in
        if lv = !best then down (2 * v) el_ else down ((2 * v) + 1) eright
    in
    (!best, down !node !right)

(* One side of edge-finding over arrays: the tasks by earliest start [by_est] and by
   latest end [by_lct], ascending, B at each task's start [be] and end [bl]. The ends are
   swept DOWNWARDS; [record j l u] for each task's latest qualifying end u, with the start
   l of least slack. With [ef] false, only [over]: called with each end whose least slack
   is negative (and B there), ends descending. Phase 1 (a gray task whose energy is
   constant, u >= thr) is the envelope's; phase 2 (est < u < thr) a prefix query a pair.
   A task leaves phase 1 at the first end below its [thr], found by a binary search
   among the ends and kept in a bucket per end. *)
let sweep ~n ~est ~lct ~lst ~dur ~res ~free ~be ~bl ~by_est ~by_lct ~ef ~poll ~record
    ~over =
  let pos = buf 0 n and last = buf 1 n in
  for p = 0 to n - 1 do
    pos.(by_est.(p)) <- p
  done;
  let p = ref (n - 1) in
  while !p >= 0 do
    let s = est.(by_est.(!p)) in
    let q = ref !p in
    while !q >= 0 && est.(by_est.(!q)) = s do
      last.(by_est.(!q)) <- !p;
      decr q
    done;
    p := !q
  done;
  (* the distinct ends, descending, and B there *)
  let us = buf 2 n and ub = buf 3 n in
  let nu = ref 0 in
  for k = n - 1 downto 0 do
    let i = by_lct.(k) in
    if k = n - 1 || lct.(i) <> lct.(by_lct.(k + 1)) then (
      us.(!nu) <- lct.(i);
      ub.(!nu) <- bl.(i);
      incr nu)
  done;
  let nu = !nu in
  let thr i = Int.max (est.(i) + dur.(i)) (est.(i) + 1) in
  let head = buf 4 (nu + 1) and next = buf 5 n in
  Array.fill head 0 (nu + 1) (-1);
  if ef then
    for i = 0 to n - 1 do
      let t = thr i in
      let lo = ref 0 and hi = ref nu in
      while !lo < !hi do
        let mid = (!lo + !hi) / 2 in
        if us.(mid) >= t then lo := mid + 1 else hi := mid
      done;
      next.(i) <- head.(!lo);
      head.(!lo) <- i
    done;
  (* 0 white, 1 gray, 2 phase 2, 3 done *)
  let state = buf 6 n in
  Array.fill state 0 n 0;
  let p2 = buf 7 n in
  let np2 = ref 0 in
  let size =
    let s = ref 1 in
    while !s < n do
      s := 2 * !s
    done;
    !s
  in
  let nd = buf 8 (12 * size) in
  for p = 0 to size - 1 do
    if p < n then
      let i = by_est.(p) in
      white nd size p ~bl:be.(i) free.(i)
    else set nd size p 0 neg neg neg neg neg
  done;
  for v = size - 1 downto 1 do
    pull nd v
  done;
  let leave i =
    off nd size pos.(i) ~bl:be.(i);
    up nd ((size + pos.(i)) / 2)
  in
  let found i u =
    state.(i) <- 3;
    let _, leaf = prefix nd size last.(i) in
    record i est.(by_est.(leaf)) u
  in
  let k = ref (n - 1) in
  for s = 0 to nu - 1 do
    let u = us.(s) and bu = ub.(s) in
    poll n;
    (* gray tasks whose energy stops being constant here *)
    let j = ref head.(s) in
    while !j >= 0 do
      let i = !j in
      if state.(i) = 1 then (
        leave i;
        if est.(i) < u then (
          state.(i) <- 2;
          p2.(!np2) <- i;
          incr np2)
        else state.(i) <- 3);
      j := next.(i)
    done;
    if nd.(8) > bu then over u bu;
    if ef then (
      (* phase 1 *)
      while nd.(11) > bu do
        let i = by_est.(find_env nd size 1 ~pos:true) in
        leave i;
        found i u
      done;
      (* phase 2, filtered in place *)
      let m = ref 0 in
      for x = 0 to !np2 - 1 do
        let i = p2.(x) in
        if state.(i) = 2 then
          if est.(i) >= u then state.(i) <- 3
          else (
            incr n_pairs;
            let w = res.(i) * (Int.min u lst.(i) - est.(i)) in
            let v, _ = prefix nd size last.(i) in
            if v > neg && v + w > bu then found i u
            else (
              p2.(!m) <- i;
              incr m))
      done;
      np2 := !m);
    (* the tasks of this end leave Theta for the next end down *)
    let u' = if s + 1 < nu then us.(s + 1) else min_int in
    while !k >= 0 && lct.(by_lct.(!k)) = u do
      let i = by_lct.(!k) in
      decr k;
      if s + 1 < nu then
        if ef && u' >= thr i then (
          state.(i) <- 1;
          gray nd size pos.(i) ~bl:be.(i) free.(i);
          up nd ((size + pos.(i)) / 2))
        else (
          leave i;
          if ef && est.(i) < u' then (
            state.(i) <- 2;
            p2.(!np2) <- i;
            incr np2)
          else state.(i) <- 3)
    done
  done

let sorted n key =
  let a = Array.init n Fun.id in
  Array.sort (fun x y -> Int.compare key.(x) key.(y)) a;
  a

let tree inp ~ef ~poll ~overload =
  let n = inp.n in
  let lower = Array.make n None and upper = Array.make n None in
  if n > 0 then (
    let est = inp.est and lct = inp.lct in
    let be = buf 9 n and bl = buf 10 n in
    for i = 0 to n - 1 do
      be.(i) <- inp.b est.(i);
      bl.(i) <- inp.b lct.(i)
    done;
    let by_est = sorted n est and by_lct = sorted n lct in
    let overs = ref [] in
    sweep ~n ~est ~lct ~lst:inp.lst ~dur:inp.dur ~res:inp.res ~free:inp.free ~be ~bl
      ~by_est ~by_lct ~ef ~poll
      ~record:(fun j l u -> lower.(j) <- Some { c_wl = l; c_wu = u; c_j = j })
      ~over:(fun u bu -> overs := (u, bu) :: !overs);
    (* the overloads in the scan's order: ends upwards, starts downwards *)
    List.iter
      (fun (wu, bu) ->
        incr n_rescan;
        let e = ref 0 in
        for k = n - 1 downto 0 do
          let i = by_est.(k) in
          let wl = est.(i) in
          if lct.(i) <= wu then e := !e + inp.free.(i);
          if (k = 0 || est.(by_est.(k - 1)) <> wl) && wl < wu && !e > 0 then
            if bu - be.(i) - !e < 0 then overload wl wu
        done)
      !overs;
    if ef then (
      (* the upper side: the lower side of the mirror t -> -t, where a task [s, s + d)
         becomes [-s - d, -s): est' = -lct, lct' = -est, lst' = -ect, B'(x) = -B(-x) *)
      let est' = buf 11 n
      and lct' = buf 12 n
      and lst' = buf 13 n in
      let be' = buf 14 n
      and bl' = buf 15 n
      and by_est' = buf 16 n
      and by_lct' = buf 17 n in
      for i = 0 to n - 1 do
        est'.(i) <- -lct.(i);
        lct'.(i) <- -est.(i);
        lst'.(i) <- -(est.(i) + inp.dur.(i));
        be'.(i) <- -bl.(i);
        bl'.(i) <- -be.(i);
        by_est'.(i) <- by_lct.(n - 1 - i);
        by_lct'.(i) <- by_est.(n - 1 - i)
      done;
      sweep ~n ~est:est' ~lct:lct' ~lst:lst' ~dur:inp.dur ~res:inp.res ~free:inp.free
        ~be:be' ~bl:bl' ~by_est:by_est' ~by_lct:by_lct' ~ef:true ~poll
        ~record:(fun j l' u' -> upper.(j) <- Some { c_wl = -u'; c_wu = -l'; c_j = j })
        ~over:(fun _ _ -> ())));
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

(* [auto]: the tree from this many tasks up, the scan below. Chosen on the first
   measurement of D-0340 (261 cumulative instances, the free search, flambda, no proof,
   1 000 nodes, fataepyc-06 shared): the detection's own time, tree against scan, was
   1.03 to 1.15 below 30 tasks, 1.00 from 30 to 50, 0.76 from 50 to 100 and 0.34 to 0.38
   above. Any value from 30 to 50 gives the same totals there. *)
let auto_from = 40

(* Both detections on [inp], compared; an invariant failure on any difference. Under
   [Check], and under BAGUETTE_DEBUG=1 whenever the tree is about to be used, so the
   debug lanes check every pass the tree serves. *)
let compare_both inp ~ef =
  let calls_s = ref [] and calls_t = ref [] in
  let rs =
    scan inp ~ef ~poll:(fun _ -> ()) ~overload:(fun l u -> calls_s := (l, u) :: !calls_s)
  in
  let rt =
    tree inp ~ef ~poll:(fun _ -> ()) ~overload:(fun l u -> calls_t := (l, u) :: !calls_t)
  in
  if rs <> rt || !calls_s <> !calls_t then
    failwith
      ("invariant violated: D-0340 the cumulative detection, tree <> scan on " ^ show inp)

let detect inp ~ef ~poll ~overload =
  incr n_det;
  n_tasks := !n_tasks + inp.n;
  let use_tree =
    match kind with Tree -> true | Auto -> inp.n >= auto_from | _ -> false
  in
  if kind = Check || (use_tree && Debug.enabled) then compare_both inp ~ef;
  if use_tree then timed (tree inp ~ef ~poll) ~overload
  else timed (scan inp ~ef ~poll) ~overload
