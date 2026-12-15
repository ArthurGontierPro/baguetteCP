(* rup_hints.ml: WHICH LINES a `rup` rests on, found and checked before the line is
   written, so that the line can carry them as its hint list (D-0397, M20-pernode-T5).

   ---------------------------------------------------------------------------
   Why
   ---------------------------------------------------------------------------

   VeriPB checks an unhinted `rup C ;` by asserting the negation of C and unit-propagating
   over its WHOLE database through its watch lists. On the proofs whose check reaches the
   hour that propagation is the check (D-0386: unhinted `rup` 58 to 99.8 % of it; D-0396:
   51 to 56 % of elitserien handball12's in `PropagationSet::propagate`), and most of it is
   spent visiting constraints that have nothing to do with C: a learned clause rests on the
   handful of trace lines its conflict analysis walked, a pruning's line on the row of its
   propagator and a ladder segment. A hinted `rup C : ~ @a @b ... ;` (D-0393,
   [Writer.rup_clause_hinted_lazy]) is checked by propagating the negation of C and then
   the listed constraints, in order, pass after pass, until a conflict or a pass that
   changes nothing (veripb-checker/src/rules/rup.rs) -- and nothing else. A hint list one
   line short is REJECTED with the RUP wording even where the unhinted line passes, so the
   list must suffice, and this module shows that it does before anything is written.

   ---------------------------------------------------------------------------
   What it does
   ---------------------------------------------------------------------------

   [find] is handed the clause and a few CANDIDATE constraints whose content the caller
   knows exactly (a trace line's clause, a learned clause, a model row), and simulates
   VeriPB's hinted check over them plus the implicit lines the encoding guarantees:

     - the LADDER of an order variable, `x_ge_(v+1) -> x_ge_v`, one model row per interior
       rung ([Encoding.consistency_ids]); asserting a rung closes the ladder at once, each
       rung with the row that set it;
     - the LINKS between two adjacent minted atoms of a bits variable, `x_ge_vh -> x_ge_vl`,
       level-0 lines ([Encoding.atom_neighbour]); the same closure along the minted atoms.

   A candidate is a clause, a PB constraint over literals, or a LINEAR row over order
   variables read as integers (the .opb row is that sum over the rungs: [x = lo + the
   rungs], [Encoding.linear_terms_int_lin_le]). A linear row is evaluated on the order
   variables' intervals, which the eager ladder closure keeps exact: its slack is the
   normalised row's slack, and it forces every open rung of a term whose coefficient
   exceeds the slack, exactly as the checker's PB propagation forces each such literal.

   When the simulation conflicts, the hint list is read back from the conflict through the
   reasons (the lines whose propagation the conflict needed, not every line that
   propagated), in the order they first propagated, the conflicting line last. When it does
   not conflict, or a bound below is passed, [find] answers [None] and the caller writes
   the unhinted line, which is what it wrote before this module.

   Why that is sound. The simulation assigns a literal only where the checker's
   propagation of the same constraint under the same assignment assigns it (a clause with
   one open literal, a PB literal whose coefficient exceeds the slack, a ladder row or a
   link with its premise set), and the checker's propagation is monotone, so its fixpoint
   over the returned list contains every assignment the simulation needed and reaches the
   conflict too. What it rests on is that each candidate's content is the line's: a
   clause the caller wrote, a model row read from the same terms the .opb was written
   from. A candidate whose content is not exactly its line's would make the checker refuse
   the line, at the line, with the RUP wording -- never accept a wrong one (the hint list
   only RESTRICTS what the checker may propagate over).

   What it costs. Nothing when the switch is off: no caller asks. On, one simulation per
   hinted line over its candidates; an order variable wider than [max_width] or a list
   longer than [max_hints] gives up (the unhinted line), so neither the solver's work nor
   a line's bytes can grow with a domain's width past those bounds. *)

module Lit = Baguette_proof.Lit
module Encoding = Baguette_proof.Encoding

(* BAGUETTE_HINTS (D-0397), off by default: unset or 0 hints nothing, 1 or all every site
   below, or a comma list of them, for measuring one site at a time:
     learned  the 1UIP learned clause (lib/core/search.ml's [learn_at_conflict])
     reason   the PB analysis's reason and conflict clauses ([pb_entry_clause],
              [pb_conflict_clause])
     trace    a pruning's trace line whose propagator's row is known (lib/core/trace.ml) *)
type sites = { learned : bool; reason : bool; trace : bool }

let sites =
  let none = { learned = false; reason = false; trace = false } in
  let all = { learned = true; reason = true; trace = true } in
  match Sys.getenv_opt "BAGUETTE_HINTS" with
  | None | Some ("" | "0" | "off") -> none
  | Some ("1" | "all" | "on") -> all
  | Some s ->
      List.fold_left
        (fun acc w ->
          match String.trim w with
          | "learned" -> { acc with learned = true }
          | "reason" -> { acc with reason = true }
          | "trace" -> { acc with trace = true }
          | other ->
              Printf.eprintf "baguette: BAGUETTE_HINTS: unknown site %S ignored\n%!" other;
              acc)
        none (String.split_on_char ',' s)

let on = sites.learned || sites.reason || sites.trace

(* ------------------------------------------------------------- literals

   A literal is resolved ONCE into an int, a SLOT, against a registry of the encoding's
   variables, so that a line's clause is kept as an int array (one word a literal) and a
   simulation reads fields and hashes nothing:

     -1 / -2      the constant true / false (a rung at or below the declared lower bound, or
                  above the upper one), -3 a literal this module does not follow (an order
                  variable wider than [max_width], an undeclared name);
     order rung   ((idx lsl 24) lor (v - lo)) lsl 2 lor pos lsl 1, [idx] the variable's index
                  in the registry, [v] the rung of `x_ge_v`, [pos] its polarity;
     other        (idx lsl 2) lor pos lsl 1 lor 1, [idx] the CELL of the PB variable (a bits
                  atom, a direct literal, a bit).

   The registry belongs to one encoding (a test that solves two models in one process gets
   a fresh one), and a variable's state in a simulation is reset lazily by an epoch. *)

let max_width = 1024

(* An order variable: its true rungs are those at or below [l], its false ones those above
   [h]. [tr] and [fr] are the DIRECT assignments, newest first, each [(a, b, e)]: rungs
   a..b set by event [e] (one rung for a clause or the negated clause, every open rung for
   a linear row that forces them). A true rung no record covers was set by the ladder from
   the nearest record above it, a false one from the nearest record below: see
   [rung_support]. Sparse, so that a variable costs its records and not its width. *)
type ovar = {
  o_name : string;
  o_lo : int;
  o_hi : int;
  bits : bool;
      (* a bits variable: its rungs are its MINTED atoms, and what carries one to the next
         is the link between two adjacent minted atoms ([Encoding.atom_neighbour]), not a
         ladder row; it has no width bound *)
  ids : int -> int option; (* the ladder row x_ge_(w+1) -> x_ge_w *)
  mutable ep : int;
  mutable l : int;
  mutable h : int;
  mutable tr : (int * int * int) list;
  mutable fr : (int * int * int) list;
}

(* Any other PB variable: its value (-1 open, 0, 1), the event that set it, and for a bits
   atom its variable and value, which the links follow. *)
type cell = {
  pv : Lit.pbvar;
  atom : (string * int) option;
  mutable cep : int;
  mutable cv : int;
  mutable ce : int;
}

type reg = {
  r_enc : Encoding.t;
  vidx : (string, int) Hashtbl.t; (* -1: not followed as an order variable *)
  mutable vars : ovar array;
  mutable nv : int;
  cidx : (Lit.pbvar, int) Hashtbl.t;
  mutable cells : cell array;
  mutable nc : int;
  mutable epoch : int;
  rowc : (int, cand option) Hashtbl.t; (* [row]'s answers, built once each *)
}

and cand =
  | Cl of int * int array  (** a clause, by its line's id *)
  | Pb of int * (int * int) array * int  (** [sum c_i l_i >= d], every [c_i > 0] *)
  | Lin of int * (int * int) array * (int * int) array * int
      (** [sum a_i x_i + sum c_j l_j >= d]: [x_i] ORDER variables (registry indices) read
          as integers, any sign of [a_i]; [l_j] slots with [c_j > 0] *)

let dummy_var =
  {
    o_name = "";
    o_lo = 0;
    o_hi = 0;
    bits = false;
    ids = (fun _ -> None);
    ep = -1;
    l = 0;
    h = 0;
    tr = [];
    fr = [];
  }

let dummy_cell = { pv = Lit.Bit ("", 0); atom = None; cep = -1; cv = -1; ce = -1 }
let the_reg : reg option ref = ref None

let reg enc =
  match !the_reg with
  | Some r when r.r_enc == enc -> r
  | _ ->
      let r =
        {
          r_enc = enc;
          vidx = Hashtbl.create 1024;
          vars = Array.make 256 dummy_var;
          nv = 0;
          cidx = Hashtbl.create 1024;
          cells = Array.make 256 dummy_cell;
          nc = 0;
          epoch = 0;
          rowc = Hashtbl.create 256;
        }
      in
      the_reg := Some r;
      r

let var_index r x =
  match Hashtbl.find_opt r.vidx x with
  | Some i -> i
  | None ->
      let i =
        match Encoding.is_bits r.r_enc x with
        | bits ->
            let lo, hi = Encoding.domain r.r_enc x in
            if (not bits) && hi - lo > max_width then -1
            else (
              if r.nv = Array.length r.vars then
                r.vars <- Array.append r.vars (Array.make r.nv dummy_var);
              r.vars.(r.nv) <-
                {
                  o_name = x;
                  o_lo = lo;
                  o_hi = hi;
                  bits;
                  ids = (if bits then fun _ -> None else Encoding.consistency_ids r.r_enc x);
                  ep = -1;
                  l = lo;
                  h = hi;
                  tr = [];
                  fr = [];
                };
              r.nv <- r.nv + 1;
              r.nv - 1)
        | exception Encoding.Undeclared _ -> -2
      in
      Hashtbl.replace r.vidx x i;
      i

let cell_index r (v : Lit.pbvar) =
  match Hashtbl.find_opt r.cidx v with
  | Some i -> i
  | None ->
      let atom =
        match v with
        | Lit.Ge (x, w) -> (
            match Encoding.is_bits r.r_enc x with
            | true -> Some (x, w)
            | false -> None
            | exception Encoding.Undeclared _ -> None)
        | Lit.Eq _ | Lit.Bit _ -> None
      in
      if r.nc = Array.length r.cells then
        r.cells <- Array.append r.cells (Array.make r.nc dummy_cell);
      r.cells.(r.nc) <- { pv = v; atom; cep = -1; cv = -1; ce = -1 };
      r.nc <- r.nc + 1;
      Hashtbl.replace r.cidx v (r.nc - 1);
      r.nc - 1

let s_true = -1
let s_false = -2
let s_unknown = -3

let slot_r r (l : Lit.t) =
  let pos = if l.Lit.positive then 2 else 0 in
  match l.Lit.v with
  | Lit.Ge (x, v) -> (
      match var_index r x with
      | -2 | -1 -> s_unknown
      | i ->
          let o = r.vars.(i) in
          if v <= o.o_lo then if pos = 2 then s_true else s_false
          else if v > o.o_hi then if pos = 2 then s_false else s_true
          else ((((i lsl 32) lor (v - o.o_lo)) lsl 2) lor pos))
  | Lit.Eq _ | Lit.Bit _ -> (cell_index r l.Lit.v lsl 2) lor pos lor 1

(* The slots of a clause's literals, for a line kept as hint content. *)
let slots enc (lits : Lit.t list) =
  let r = reg enc in
  Array.of_list (List.map (slot_r r) lits)

let negate_slot s = if s = s_true then s_false else if s = s_false then s_true else s lxor 2

(* The literal a slot stands for (the root units [find] asks for are written from it). *)
let slot_lit r s : Lit.t option =
  if s < 0 then None
  else
    let pos = s land 2 <> 0 in
    let p = s lsr 2 in
    if s land 1 = 1 then
      let c = r.cells.(p) in
      Some { Lit.v = c.pv; positive = pos }
    else
      let o = r.vars.(p lsr 32) in
      Some { Lit.v = Lit.Ge (o.o_name, o.o_lo + (p land 0xFFFFFFFF)); positive = pos }

let cid_of = function Cl (c, _) | Pb (c, _, _) | Lin (c, _, _, _) -> c

(* The bounds past which [find] gives up: more than [max_hints] lines in the answer, more
   than [max_events] assignments, or a literal it does not follow. Chosen, not measured:
   the hint lists of D-0393 inline at most 16 ladder rows; these let a whole ladder segment
   of a moderate domain in. BAGUETTE_HINT_MAX overrides [max_hints]. *)
let max_hints =
  match Option.bind (Sys.getenv_opt "BAGUETTE_HINT_MAX") int_of_string_opt with
  | Some n when n > 0 -> n
  | _ -> 256

let max_events = 1 lsl 16

(* ------------------------------------------------------------------ state *)

(* An event is one assignment: what set it ([k_neg] the negated clause, [k_link] a link,
   [k_cand] a candidate), the id of the line, and what it needed ([ante]: the event of the
   atom a link continues from, or the candidate's index). Events are numbered in
   assignment order, so an event's number is its stamp. A rung the ladder set has no event
   of its own: it is read off its variable's records, with the ladder rows that carried it. *)
let k_neg = 0
let k_link = 2
let k_cand = 3

type st = {
  r : reg;
  mutable kind : int array;
  mutable cid : int array;
  mutable ante : int array;
  mutable round : int array; (* a candidate's event: the stamp its propagation began at *)
  mutable n : int;
  mutable now : int; (* the stamp the running candidate's propagation began at *)
}

exception Give_up

exception Conflict of (int * int list) * int
(* what made the contradicted literal hold (its event, its ladder rows), and the event that
   contradicts it *)

let new_event st kind cid ante =
  if st.n >= max_events then raise Give_up;
  if st.n = Array.length st.kind then (
    let grow a = Array.append a (Array.make (Array.length a) 0) in
    st.kind <- grow st.kind;
    st.cid <- grow st.cid;
    st.ante <- grow st.ante;
    st.round <- grow st.round);
  let e = st.n in
  st.kind.(e) <- kind;
  st.cid.(e) <- cid;
  st.ante.(e) <- ante;
  st.round.(e) <- st.now;
  st.n <- e + 1;
  e

(* A variable or a cell, reset to "nothing assigned" the first time this simulation reads it. *)
let ov st i =
  let o = Array.unsafe_get st.r.vars i in
  if o.ep <> st.r.epoch then (
    o.ep <- st.r.epoch;
    o.l <- o.o_lo;
    o.h <- o.o_hi;
    o.tr <- [];
    o.fr <- []);
  o

let cl st i =
  let c = Array.unsafe_get st.r.cells i in
  if c.cep <> st.r.epoch then (
    c.cep <- st.r.epoch;
    c.cv <- -1;
    c.ce <- -1);
  c

(* The value of a slot: 1 true, 0 false, -1 open. *)
let value st s =
  if s < 0 then if s = s_true then 1 else if s = s_false then 0 else raise Give_up
  else
    let pos = s land 2 <> 0 in
    let p = s lsr 2 in
    let r =
      if s land 1 = 1 then (cl st p).cv
      else
        let o = ov st (p lsr 32) in
        let v = o.o_lo + (p land 0xFFFFFFFF) in
        if v <= o.l then 1 else if v > o.h then 0 else -1
    in
    if r < 0 || pos then r else 1 - r

(* The same for an atom [u] of a bits variable: the nearest record, and the links between
   the adjacent minted atoms from its atom to [u]. *)
let bits_support st o u ~true_side =
  let x = o.o_name in
  if true_side then
    match List.find_opt (fun (a, b, _) -> a <= u && u <= b) o.tr with
    | Some (_, _, e) -> (e, [])
    | None ->
        let a, e =
          List.fold_left
            (fun (ba, be) (a, _, e) -> if a > u && a < ba then (a, e) else (ba, be))
            (max_int, -1) o.tr
        in
        if e < 0 then raise Give_up;
        (* the links x_ge_w -> x_ge_(next minted below w), from a down to u *)
        let rec chain w acc =
          if w <= u then List.rev acc
          else
            match Encoding.atom_neighbour st.r.r_enc x w ~below:true with
            | Some (w', id) when w' >= u -> chain w' (id :: acc)
            | _ -> raise Give_up
        in
        (e, chain a [])
  else
    match List.find_opt (fun (a, b, _) -> a <= u && u <= b) o.fr with
    | Some (_, _, e) -> (e, [])
    | None ->
        let b, e =
          List.fold_left
            (fun (bb, be) (_, b, e) -> if b < u && b > bb then (b, e) else (bb, be))
            (min_int, -1) o.fr
        in
        if e < 0 then raise Give_up;
        (* x_ge_b false; the links x_ge_(next minted above w) -> x_ge_w, from b up to u *)
        let rec chain w acc =
          if w >= u then List.rev acc
          else
            match Encoding.atom_neighbour st.r.r_enc x w ~below:false with
            | Some (w', id) when w' <= u -> chain w' (id :: acc)
            | _ -> raise Give_up
        in
        (e, chain b [])

(* What made rung [u] of [o] true ([true_side]) or false: the direct event, and the ladder
   rows from that record's rung to [u], in the order they carry it. -1 for a constant. *)
let rung_support st o u ~true_side =
  if o.bits then bits_support st o u ~true_side
  else if true_side then
    if u <= o.o_lo then (-1, [])
    else
      match List.find_opt (fun (a, b, _) -> a <= u && u <= b) o.tr with
      | Some (_, _, e) -> (e, [])
      | None ->
          (* the nearest record above: the rungs below it were the ladder's *)
          let a, e =
            List.fold_left
              (fun (ba, be) (a, _, e) -> if a > u && a < ba then (a, e) else (ba, be))
              (max_int, -1) o.tr
          in
          if e < 0 then raise Give_up;
          (* the rows x_ge_(w+1) -> x_ge_w for w = a-1 down to u, in that order *)
          let rec chain w acc =
            if w < u then List.rev acc
            else match o.ids w with Some id -> chain (w - 1) (id :: acc) | None -> raise Give_up
          in
          (e, chain (a - 1) [])
  else if u > o.o_hi then (-1, [])
  else
    match List.find_opt (fun (a, b, _) -> a <= u && u <= b) o.fr with
    | Some (_, _, e) -> (e, [])
    | None ->
        let b, e =
          List.fold_left
            (fun (bb, be) (_, b, e) -> if b < u && b > bb then (b, e) else (bb, be))
            (min_int, -1) o.fr
        in
        if e < 0 then raise Give_up;
        (* the rows x_ge_(w+1) -> x_ge_w for w = b up to u-1, in that order *)
        let rec chain w acc =
          if w >= u then List.rev acc
          else match o.ids w with Some id -> chain (w + 1) (id :: acc) | None -> raise Give_up
        in
        (e, chain b [])

(* What made slot [s] FALSE (it is false): its event and ladder rows. *)
let false_support st s =
  if s < 0 then (-1, [])
  else
    let pos = s land 2 <> 0 in
    let p = s lsr 2 in
    if s land 1 = 1 then ((cl st p).ce, [])
    else
      let o = ov st (p lsr 32) in
      rung_support st o (o.o_lo + (p land 0xFFFFFFFF)) ~true_side:(not pos)

(* Make slot [s] true, set by an event of [kind]/[cid]/[ante]; the ladder is implicit in
   the records, the links between bits atoms are followed. *)
let rec assign st s kind cid ante =
  match value st s with
  | 1 -> ()
  | 0 -> raise (Conflict (false_support st s, new_event st kind cid ante))
  | _ ->
      let pos = s land 2 <> 0 in
      let p = s lsr 2 in
      if s land 1 = 1 then (
        let c = cl st p in
        let e = new_event st kind cid ante in
        c.cv <- (if pos then 1 else 0);
        c.ce <- e;
        match c.atom with
        | Some (x, v) -> (
            (* a bits atom: the link to the adjacent minted atom *)
            match Encoding.atom_neighbour st.r.r_enc x v ~below:pos with
            | Some (u, id) ->
                let next = slot_r st.r (if pos then Lit.ge x u else Lit.negate (Lit.ge x u)) in
                assign st next k_link id e
            | None -> ())
        | None -> ())
      else
        let o = ov st (p lsr 32) in
        let v = o.o_lo + (p land 0xFFFFFFFF) in
        let e = new_event st kind cid ante in
        if pos then (
          o.tr <- (v, v, e) :: o.tr;
          o.l <- v)
        else (
          o.fr <- (v, v, e) :: o.fr;
          o.h <- v - 1)

(* ------------------------------------------------------------- propagation *)

(* One candidate, once: [`Conflict], [`Changed] or [`Quiet]. *)
let propagate st i c =
  match c with
  | Cl (id, lits) ->
      let opn = ref 0 and n_open = ref 0 and sat = ref false in
      let n = Array.length lits in
      let j = ref 0 in
      while (not !sat) && !j < n do
        let l = Array.unsafe_get lits !j in
        (match value st l with
        | 1 -> sat := true
        | 0 -> ()
        | _ ->
            incr n_open;
            opn := l);
        incr j
      done;
      if !sat then `Quiet
      else if !n_open = 0 then `Conflict
      else if !n_open = 1 then (
        assign st !opn k_cand id i;
        `Changed)
      else `Quiet
  | Pb (id, terms, d) ->
      let s = ref (-d) in
      Array.iter (fun (c, l) -> if value st l <> 0 then s := !s + c) terms;
      if !s < 0 then `Conflict
      else
        let ch = ref false in
        Array.iter
          (fun (c, l) ->
            if c > !s && value st l < 0 then (
              assign st l k_cand id i;
              ch := true))
          terms;
        if !ch then `Changed else `Quiet
  | Lin (id, ints, terms, d) ->
      let s = ref (-d) in
      Array.iter
        (fun (a, x) ->
          let o = ov st x in
          s := !s + if a > 0 then a * o.h else a * o.l)
        ints;
      Array.iter (fun (c, l) -> if value st l <> 0 then s := !s + c) terms;
      if !s < 0 then `Conflict
      else
        let ch = ref false in
        Array.iter
          (fun (a, x) ->
            let o = ov st x in
            if abs a > !s && o.l < o.h then (
              (* every open rung, each by this row, as the checker forces each literal *)
              let e = new_event st k_cand id i in
              if a > 0 then (
                o.tr <- (o.l + 1, o.h, e) :: o.tr;
                o.l <- o.h)
              else (
                o.fr <- (o.l + 1, o.h, e) :: o.fr;
                o.h <- o.l);
              ch := true))
          ints;
        Array.iter
          (fun (c, l) ->
            if c > !s && value st l < 0 then (
              assign st l k_cand id i;
              ch := true))
          terms;
        if !ch then `Changed else `Quiet

(* The supports of the literals candidate [c] read as false when it acted at stamp [before]
   (every one for the conflict, [before] = max_int): [f event ladder_rows]. *)
let antecedents st c before f =
  let lit l =
    if value st l = 0 then
      let e, lad = false_support st l in
      if e >= 0 && e < before then f e lad
  in
  match c with
  | Cl (_, lits) -> Array.iter lit lits
  | Pb (_, terms, _) -> Array.iter (fun (_, l) -> lit l) terms
  | Lin (_, ints, terms, _) ->
      Array.iter
        (fun (a, x) ->
          let o = ov st x in
          (* a > 0 reads the false rungs, a < 0 the true ones *)
          if a > 0 then
            for u = o.h + 1 to o.o_hi do
              let e, lad = rung_support st o u ~true_side:false in
              if e >= 0 && e < before then f e lad
            done
          else
            for u = o.o_lo + 1 to o.l do
              let e, lad = rung_support st o u ~true_side:true in
              if e >= 0 && e < before then f e lad
            done)
        ints;
      Array.iter (fun (_, l) -> lit l) terms

(* The hint list, read back from the conflict of candidate [ci] (or of the supports [ce]
   when the conflict was an assignment contradicting one): every needed event's line, and
   the ladder rows that carried a needed rung, ordered by the stamp of the event they
   follow. *)
let collect st (cands : cand array) ~ci ~ce =
  let need = Array.make st.n false in
  let stack = ref [] in
  (* ladder rows: id -> (stamp, position in its chain) *)
  let lad = Hashtbl.create 32 in
  let seq = ref 0 in
  let push e rows =
    if e >= 0 then (
      List.iter
        (fun id ->
          if not (Hashtbl.mem lad id) then (
            incr seq;
            Hashtbl.replace lad id (e, !seq)))
        rows;
      if not need.(e) then (
        need.(e) <- true;
        stack := e :: !stack))
  in
  let read = Hashtbl.create 16 in
  (match ci with Some i -> antecedents st cands.(i) max_int push | None -> ());
  List.iter (fun (e, rows) -> push e rows) ce;
  while !stack <> [] do
    match !stack with
    | [] -> ()
    | e :: rest ->
        stack := rest;
        let k = st.kind.(e) in
        if k = k_link then push st.ante.(e) []
        else if k = k_cand then (
          let key = (st.ante.(e), st.round.(e)) in
          if not (Hashtbl.mem read key) then (
            Hashtbl.replace read key ();
            antecedents st cands.(st.ante.(e)) st.round.(e) push))
  done;
  (* (stamp, order, id): an event's line before the ladder rows that follow it *)
  let items = ref [] in
  for e = 0 to st.n - 1 do
    if need.(e) && st.kind.(e) <> k_neg then items := (e, 0, st.cid.(e)) :: !items
  done;
  Hashtbl.iter (fun id (e, q) -> items := (e, q, id) :: !items) lad;
  let items = List.sort compare !items in
  let seen = Hashtbl.create 32 and out = ref [] and len = ref 0 in
  let add id =
    if not (Hashtbl.mem seen id) then (
      Hashtbl.replace seen id ();
      out := id :: !out;
      incr len;
      if !len > max_hints then raise Give_up)
  in
  List.iter (fun (_, _, id) -> add id) items;
  (match ci with Some i -> add (cid_of cands.(i)) | None -> ());
  List.rev !out

(* ----------------------------------------------------------- candidates *)

let clause_cand enc cid lits = Cl (cid, slots enc lits)

(* The MODEL ROWS a trace line may rest on, by their id: lib/core/prop/linear.ml registers
   each [Linear] row as it is made (under BAGUETTE_HINTS=trace only), with the terms and
   constant the .opb row was written from, [sum a x <= rhs], read as the candidate
   [sum -a x >= -rhs] over order variables. A reified family's pieces are [Linear] rows too,
   so a pruning whose derivation cites [Model_row id] finds its row here (lib/core/trace.ml's
   [row_cands]). A row with a variable this module does not follow as an order variable (a
   bits term) is no candidate. *)
let rows : (int, (int * string) list Lazy.t * int) Hashtbl.t =
  Hashtbl.create (if sites.trace then 1024 else 1)

let register_row cid (terms : (int * string) list Lazy.t) rhs =
  if sites.trace then Hashtbl.replace rows cid (terms, rhs)

let row enc cid =
  let r = reg enc in
  match Hashtbl.find_opt r.rowc cid with
  | Some c -> c
  | None ->
      let c =
        match Hashtbl.find_opt rows cid with
        | None -> None
        | Some (terms, rhs) -> (
            try
              let ints =
                List.map
                  (fun (a, x) ->
                    match var_index r x with i when i >= 0 -> (-a, i) | _ -> raise Exit)
                  (Lazy.force terms)
              in
              Some (Lin (cid, Array.of_list ints, [||], -rhs))
            with Exit -> None)
      in
      Hashtbl.replace r.rowc cid c;
      c

(* The answer counters by site, read by BAGUETTE_DIAG=1: found, none, gave up, hints. *)
let counters : (string, int array) Hashtbl.t = Hashtbl.create 8

let count site k n =
  let a =
    match Hashtbl.find_opt counters site with
    | Some a -> a
    | None ->
        let a = Array.make 4 0 in
        Hashtbl.replace counters site a;
        a
  in
  a.(k) <- a.(k) + n

let () =
  if on && Sys.getenv_opt "BAGUETTE_DIAG" = Some "1" then
    at_exit (fun () ->
        Hashtbl.iter
          (fun site a ->
            Printf.eprintf
              "baguette: hints (D-0397) %s: hinted=%d unhinted=%d gave_up=%d hints=%d\n" site
              a.(0) a.(1) a.(2) a.(3))
          counters)

(* The hint list of `rup clause` over [cands], or [None]. [root x] is the bounds [x] has at
   level 0 when they are tighter than its declared ones: the literals of the candidates
   that hold at level 0 are given as UNIT candidates, with a negative placeholder id each,
   and the answer pairs every placeholder it cites with the literal of its unit, which the
   caller writes (lib/core/trace.ml's [hints_for]). *)
let tm = Sys.getenv_opt "BAGUETTE_HINTS_TIME" = Some "1"
let t_find = ref 0.0
let w_find = ref 0.0
let n_ev = ref 0
let n_cand = ref 0

let () =
  if tm then
    at_exit (fun () ->
        Printf.eprintf "hints find: %.2f s %.0f words events %d cands %d\n" !t_find !w_find !n_ev
          !n_cand)

let rec find ?site ?root enc ~clause cands =
  if tm then (
    let t0 = Sys.time () and w0 = Gc.minor_words () in
    let r = find_ ?site ?root enc ~clause cands in
    t_find := !t_find +. (Sys.time () -. t0);
    w_find := !w_find +. (Gc.minor_words () -. w0);
    n_cand := !n_cand + List.length cands;
    r)
  else find_ ?site ?root enc ~clause cands

and find_ ?(site = "other") ?(root = fun (_ : string) -> None) enc ~clause (cands : cand list)
    : (int list * (int * Lit.t) list) option =
  let r = reg enc in
  r.epoch <- r.epoch + 1;
  let st =
    {
      r;
      kind = Array.make 64 0;
      cid = Array.make 64 0;
      ante = Array.make 64 0;
      round = Array.make 64 0;
      n = 0;
      now = 0;
    }
  in
  let result =
    try
      (* the root units: an order variable's root bounds once each, a bits atom the root
         decides itself (its root bound need not be a minted atom) *)
      let units = Hashtbl.create 8 and next = ref 0 and done_vars = Hashtbl.create 16 in
      let add us =
        if not (Hashtbl.mem units us) then (
          decr next;
          Hashtbl.replace units us !next)
      in
      let rung i o v pos = ((((i lsl 32) lor (v - o.o_lo)) lsl 2) lor if pos then 2 else 0) in
      let unit s =
        if s >= 0 && s land 1 = 0 then
          let p = s lsr 2 in
          let i = p lsr 32 in
          let o = r.vars.(i) in
          if o.bits then (
            match root o.o_name with
            | None -> ()
            | Some (rl, rh) ->
                let v = o.o_lo + (p land 0xFFFFFFFF) in
                if v <= rl then add (s lor 2) else if v > rh then add (s land lnot 2))
          else if not (Hashtbl.mem done_vars i) then (
            Hashtbl.replace done_vars i ();
            match root o.o_name with
            | None -> ()
            | Some (rl, rh) ->
                if rl > o.o_lo && rl <= o.o_hi then add (rung i o rl true);
                if rh < o.o_hi && rh >= o.o_lo then add (rung i o (rh + 1) false))
      in
      List.iter
        (function
          | Cl (_, ls) -> Array.iter unit ls
          | Pb (_, ts, _) | Lin (_, _, ts, _) -> Array.iter (fun (_, l) -> unit l) ts)
        cands;
      let ucands = Hashtbl.fold (fun us ph acc -> Cl (ph, [| us |]) :: acc) units [] in
      let cands = Array.of_list (ucands @ cands) in
      let hints =
        try
          (* the negated clause: every literal false *)
          List.iter (fun l -> assign st (negate_slot (slot_r r l)) k_neg 0 (-1)) clause;
          let rec pass () =
            let ch = ref false in
            let res = ref None in
            (try
               Array.iteri
                 (fun i c ->
                   st.now <- st.n;
                   match propagate st i c with
                   | `Conflict ->
                       res := Some (collect st cands ~ci:(Some i) ~ce:[]);
                       raise Exit
                   | `Changed -> ch := true
                   | `Quiet -> ())
                 cands
             with Exit -> ());
            match !res with Some h -> Some h | None -> if !ch then pass () else None
          in
          pass ()
        with Conflict ((e, rows), e') ->
          (* an assignment contradicted a literal already set: the two supports *)
          Some (collect st cands ~ci:None ~ce:[ (e, rows); (e', []) ])
      in
      if tm then n_ev := !n_ev + st.n;
      match hints with
      | None | Some [] -> None
      | Some hs ->
          let placeholders =
            Hashtbl.fold
              (fun us ph acc ->
                if List.mem ph hs then
                  match slot_lit r us with Some l -> (ph, l) :: acc | None -> acc
                else acc)
              units []
          in
          Some (hs, placeholders)
    with Give_up ->
      count site 2 1;
      None
  in
  (match result with
  | Some (h, _) ->
      count site 0 1;
      count site 3 (List.length h)
  | None -> count site 1 1);
  result
