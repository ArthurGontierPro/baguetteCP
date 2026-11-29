(* The front end's output: a flat, solver-agnostic description of a FlatZinc model. Two
   readers build one, builder.ml from a `.fzn` file and lib/scp/reader.ml from a `.scp`
   file. compile.ml turns it into the store, the PB encoding and the propagator
   instances, and is the one place where the front end meets lib/core.

   The type is defined *here* and not in Baguette_core, so that nothing in core depends
   on it: the dependency direction in docs/ARCHITECTURE.md is `flatzinc -> core`, and
   the translation into core's types is compile.ml's, on the front end's side of the
   boundary. It was placed here first because core was being written in parallel (tasks
   M1-T1 to M1-T5: the domain, the store and the engine), and the front end should not
   wait for that API to settle.

   The second half of the file is [check_assignment], the independent solution check
   (invariant I-S1). *)

(* A table keyed by an identifier, for the front end's name lookups (builder.ml's
   environment, compile.ml's collision check). Over [String] with [String.equal],
   because a polymorphic [Hashtbl] compares its keys through [compare_val] and these
   tables are probed once per name occurrence in the file; this was one of the levers of
   the front end's file-by-file cost review (M16-file-review-T5, D-0193). *)
module Names = Hashtbl.Make (struct
  type t = string

  let equal = String.equal
  let hash (s : string) = Hashtbl.hash s
end)

type domain =
  | Dbool (* a `var bool`: treated as 0/1 *)
  | Drange of int * int (* inclusive *)
  | Dset of int list (* sorted, duplicate-free, non-empty *)

type var = { v_name : string; v_dom : domain; v_pos : Pos.t }

(* A constraint argument after name resolution: either a literal integer (a parameter,
   a bool, or an inline constant) or an index into [t.vars]. *)
type operand = Const of int | Var of int

(* The linear constructors of [cstr] below ([Int_lin_le], [Int_lin_eq], [Int_lin_ne],
   [Int_lin_le_reif]) are normalised: constant entries of the FlatZinc variable array are
   folded into the right-hand side, so a term list, of (coefficient, variable index)
   pairs, only ever mentions real variables. A term list may repeat a variable index;
   propagators are free to merge. *)
(* The auxiliary Booleans one arithmetic constraint (int_times, int_div, int_abs) needs,
   as indices into [vars]. lib/flatzinc/arith_aux.ml creates them.

   [x_sign], when present, is defined as `b <-> x >= 0` and splits the sign of the
   first operand; it is absent when the declared domain of x settles the sign on its
   own. [y_ge] maps a value v to the index of the Boolean defined as `b_v <-> y >= v`,
   for each v strictly inside the declared domain of the case variable y; the two ends
   need no Boolean. [Int_abs] uses only [x_sign] and always has [y_ge = []].

   [split] says which case split the constraint carries (D-0276). [Values] is D-0060's,
   one group per value of y, over [y_ge]. [Binary] is the split of BAGUETTE_ARITH_SPLIT=bits
   (lib/flatzinc/arith_aux.ml says when): y = [base] + sum_j 2^j t_j over the Booleans
   [bits] = [t_0; t_1; ...], and [prods] = [w_0; w_1; ...] the integers defined as
   w_j = t_j * m, where m is int_times's first operand or int_div's quotient (empty when m
   is a constant, or when y has width 1, where t_0 = y - base needs no variable at all);
   [y_sign], for int_div, is `S <-> y >= 0` when y's declared domain straddles zero. A
   [Binary] split has [y_ge = []]. *)
type split =
  | Values
  | Binary of { base : int; bits : int list; prods : int list; y_sign : int option }

type aux = { x_sign : int option; y_ge : (int * int) list; split : split }

(* `regular` as a native constraint (D-0146: a layered graph of state flags, every pruning
   one `rup`; task M7-T28, the decomposed globals that cost the search most).
   `baguette_regular(x, Q, smin, d, q0, F, s)`, the DFA of mznlib/fzn_regular.mzn: the
   word [r_xs] (n letters) drives the automaton with states [1..r_nq] from [r_q0];
   [r_delta] is the transition table row-major over the symbol range
   [r_smin .. r_smin + w - 1] (w = |r_delta| / r_nq), 0 meaning "fail", so a letter
   outside that range or mapped to 0 fails; [r_final] are the accepting states.
   [r_flags] are the (n + 1) * Q STATE FLAGS the library introduces, layer-major
   ([r_flags] at [i * Q + q - 1] is "after i letters the automaton is in q"), and they
   are PART OF THE RELATION: exactly the run's states are 1 (lib/core/prop/regular.ml's
   header). *)
type regular = {
  r_xs : operand list;
  r_nq : int;
  r_smin : int;
  r_delta : int array;
  r_q0 : int;
  r_final : int array;
  r_flags : operand list;
}

(* The run of [r] over the letters [word]: [Some states] (n + 1 of them, the start first)
   when every transition is defined, [None] at the first failing one. The one place the
   DFA's semantics is written on the front-end side; [check_assignment] grades a solution
   with it. *)
let regular_run r word =
  let w = Array.length r.r_delta / r.r_nq in
  let step q v =
    let k = v - r.r_smin in
    if k < 0 || k >= w then 0 else r.r_delta.(((q - 1) * w) + k)
  in
  let rec go q acc = function
    | [] -> Some (List.rev acc)
    | v :: rest ->
        let q' = step q v in
        if q' <= 0 || q' > r.r_nq then None else go q' (q' :: acc) rest
  in
  if r.r_q0 < 1 || r.r_q0 > r.r_nq then None else go r.r_q0 [ r.r_q0 ] word

(* `inverse` as a native constraint (D-0151 section 2: channel filtering, then
   all_different over each array; task M7-T28). `baguette_inverse(f, fmin, g, gmin)`,
   std's fzn_inverse through mznlib/fzn_inverse.mzn: position k of [inv_f] is
   f_(inv_fmin + k), position k of [inv_g] is g_(inv_gmin + k), and the RELATION is
   f_i = j <-> g_j = i with every value of f an index of g and every value of g an index
   of f (lib/core/prop/inverse.ml's header). *)
type inverse = {
  inv_f : operand list;
  inv_fmin : int;
  inv_g : operand list;
  inv_gmin : int;
}

(* `member` as a native constraint (D-0159: one selector per position as a store
   variable; task M7-T28). `baguette_member(x, y, b)`, std's fzn_member_int (and
   fzn_member_bool, over 0..1) through mznlib/fzn_member_int.mzn: [mem_b] are the
   SELECTOR Booleans the library introduces, one per position of [mem_x], and they are
   PART OF THE RELATION: y is one of the x, every selector set names a position equal to
   y, and one is set (lib/core/prop/member.ml's header). *)
type member = { mem_x : operand list; mem_y : operand; mem_b : operand list }

(* `table` as a native constraint (D-0206: one selector per tuple, each tuple one row of
   the .opb; task M18-coverage-T1). `baguette_table(x, t, s)` (and `baguette_table_bool`,
   over 0..1), std's fzn_table_int / fzn_table_bool through mznlib/fzn_table_int.mzn:
   [tab_t] is the tuples flattened row-major, [List.length tab_s] of them of
   [List.length tab_x] values each, and [tab_s] the SELECTOR Booleans the library
   introduces, one per tuple. They are PART OF THE RELATION: some selector is set, and
   every set selector names a tuple equal to x (lib/core/prop/table.ml's header). *)
type table = { tab_x : operand list; tab_t : int array; tab_s : operand list }

(* `circuit` as a native constraint (D-0217: MTZ position variables, the subtour cut
   derived in the proof; task M18-coverage-T3). `baguette_circuit(xs, pos, root)`, std's
   fzn_circuit through mznlib/fzn_circuit.mzn: [cir_x] the successors of the nodes root,
   root + 1, ..., [cir_pos] the POSITIONS of the nodes other than the root (root + 1
   first), which the library introduces and which are PART OF THE RELATION: the
   successors form one cycle through every node and each position is its node's distance
   from the root along it (lib/core/prop/circuit.ml's header). *)
type circuit = { cir_x : operand list; cir_pos : operand list; cir_root : int }

type cstr =
  | Int_lin_le of (int * int) list * int (* sum coeff*x_i <= rhs *)
  | Int_lin_eq of (int * int) list * int (* sum coeff*x_i  = rhs *)
  | Int_lin_ne of (int * int) list * int (* sum coeff*x_i <> rhs *)
  | Int_le of operand * operand (* a <= b *)
  | Int_lt of operand * operand (* a <  b *)
  | Int_eq of operand * operand (* a  = b *)
  | Int_ne of operand * operand (* a <> b *)
  (* ------------------------------------------------------------------ Booleans (M2).

     Every operand below is Boolean: a `var bool` (whose domain is [Dbool], i.e. the
     integers {0, 1}, because Booleans use the order encoding on [0, 1], D-0007) or a
     folded constant 0/1. The builder folds `true`/`false` and bool parameters to
     [Const 1]/[Const 0] while resolving names, exactly as it does for integers, so
     nothing here needs a second operand type; lib/flatzinc/compile.ml checks that each
     operand really is Boolean and says so with a position when it is not.

     [Bool2int] is the exception, and it is the seam the whole Boolean vertical turns
     on: its *first* operand is Boolean and its second is an ordinary integer operand. *)
  | Bool_clause of operand list * operand list
    (* `bool_clause(pos, neg)`: the disjunction
         pos_1 \/ ... \/ pos_p \/ ~neg_1 \/ ... \/ ~neg_q.
       Either list may be empty; both empty is the false clause, which is a legal
       (unsatisfiable) model and not an error -- see compile.ml's ground-constraint
       argument. *)
  | Array_bool_or of operand list * operand
    (* `array_bool_or(as, r)`: r <-> (as_1 \/ ... \/ as_n). Reified, both ways; an
       empty [as] forces r false. *)
  | Array_bool_and of operand list * operand
    (* `array_bool_and(as, r)`: r <-> (as_1 /\ ... /\ as_n). An empty [as] forces r
       true. *)
  | Bool2int of operand * operand
    (* `bool2int(b, x)`: x = b, with b Boolean and x an integer operand. *)
  | Bool_eq of operand * operand (* `bool_eq(a, b)`: a <-> b *)
  | Bool_not of operand * operand (* `bool_not(a, b)`: a <-> ~b *)
  (* ------------------------------------------------------- reified forms (M3).

     The reifier (the last operand of each) is Boolean; the constrained operands are
     ordinary integers. SPEC 2.1's M3 row is exactly these four, and they share one
     dispatcher on the solver side (lib/core/prop/reif.ml, roadmap M3-T4: the author of a
     reified form supplies enforce-hold, enforce-not-hold and entailment, the dispatcher
     does the rest), so the two comparison forms keep the two-operand shape the unreified
     builtins have rather than being normalised to linear terms here -- compile.ml does
     that once, in the one place that also posts the rows. *)
  | Int_lin_le_reif of (int * int) list * int * operand
    (* `int_lin_le_reif(as, bs, c, r)`: r <-> (sum as*bs <= c). *)
  | Int_le_reif of operand * operand * operand (* r <-> (a <= b) *)
  | Int_eq_reif of operand * operand * operand (* r <-> (a  = b) *)
  | Int_ne_reif of operand * operand * operand (* r <-> (a <> b) *)
  (* ------------------------------------------------- the arithmetic family (M4).

     `int_times(x, y, z)`: x * y = z. `int_div(x, y, q)`: q = x div y, truncating toward
     zero, with y = 0 unsatisfiable rather than an error (docs/SPEC.md 2.1, D-0033).
     `int_abs(x, z)`: z = |x|.

     Each carries an [aux] because none of the three is linear, and the case split
     that makes it linear needs Boolean variables that must exist in [vars] before
     lib/flatzinc/compile.ml builds the store -- which is why the builder creates
     them and the constraint carries their indices, rather than the compiler
     inventing them where it is too late. lib/core/prop/arith.ml's header states
     what rows they guard.

     They are kept as their own constructors rather than decomposed away here so
     that [check_assignment] below judges a solution against the RELATION, exactly
     as docs/SPEC.md states it, and not against the decomposition. An oracle that
     re-checked the decomposition would agree with a decomposition that is wrong. *)
  | Int_times of operand * operand * operand * aux
  | Int_div of operand * operand * operand * aux
  | Int_abs of operand * operand * aux
  (* `all_different_int(xs)` (M4-T1): the operands take pairwise distinct values.
     Kept as the RELATION and not as its pairwise decomposition, for the reason the
     comment above [Int_times] gives -- [check_assignment] must judge a solution
     against what SPEC 2.1 says the constraint means, never against the shape
     lib/flatzinc/compile.ml happens to post for it. *)
  | All_different of operand list
  (* `fzn_global_cardinality(xs, cover, counts)` (M7-T16, the global_cardinality
     propagator): for each position i, `counts[i]` is exactly how many of `xs` take the
     value `cover[i]`. The cover is an array of CONSTANTS (SPEC 2.1's form, and the only
     one lib/core/prop/gcc.ml's model rows can be built over); the counts are operands, so
     a fixed cardinality is the degenerate case rather than a different constructor.

     Kept as the RELATION for the reason [All_different] is: [check_assignment] must
     judge a solution against what the constraint MEANS, never against the rows
     lib/flatzinc/compile.ml happens to post. That matters more here than anywhere,
     because the whole point of a gcc propagator is that it infers things the
     decomposition does not -- an oracle written against the decomposition could not
     tell a stronger propagator from a wrong one.

     Note what the relation does NOT say: nothing constrains an `xs` to take a cover
     value at all. `global_cardinality` is the OPEN form; the closed form is a different
     builtin. *)
  | Global_cardinality of operand list * int array * operand list
  (* `array_int_maximum(m, xs)` / `array_int_minimum(m, xs)` (M4-T9): m is the largest
     (resp. smallest) of [xs], which must be non-empty. Kept as the RELATION for
     [All_different]'s reason: lib/flatzinc/compile.ml posts n linear rows plus a
     per-value clause family for it (lib/core/prop/maxmin.ml's header), and the oracle
     must judge a solution against what the constraint means, not against those. *)
  | Array_int_maximum of operand * operand list
  | Array_int_minimum of operand * operand list
  (* `baguette_cumulative(s, d, r, cap)` (M4-T10; D-0096 chose time-table filtering over
     capacity rows on the order literals): at every time point the tasks running there --
     task i over [s_i, s_i + d_i - 1] -- use at most [cap], task i using [r_i]. Durations,
     resources and the capacity are CONSTANTS (the only form lib/core/prop/cumulative.ml's
     rows are built over; mznlib routes the rest to std's decomposition). `disjunctive`
     reaches it as cap = 1, r_i = 1. Kept as the RELATION for [All_different]'s reason. *)
  | Cumulative of operand list * int array * int array * int
  (* `array_int_element(idx, as, c)` (M4-T3): [as] is a CONSTANT array and the index is
     1-BASED, so the relation is `as[idx] = c` with `idx` in `1..|as|`. The array is an
     `int array` and not an `operand list` because SPEC 2.1's M4 row admits only the
     constant form; a var-array element would be a different builtin with a different
     propagator, and representing it as operands here would let the front end build one
     nothing downstream can post.

     The index bound is PART OF THE RELATION and not a side condition: `idx = 0` does not
     make the constraint vacuous, it makes it false. [check_assignment] below says so,
     which is what stops the decomposition from being graded against itself. *)
  | Array_int_element of operand * int array * operand
  (* M7-T28 (D-0146): see [regular] above. *)
  | Regular of regular
  (* M7-T28 (D-0151): see [inverse] above. *)
  | Inverse of inverse
  (* M7-T28 (D-0159): see [member] above. *)
  | Member of member
  (* M18-coverage-T1 (D-0206): see [table] above. *)
  | Table of table
  (* M18-coverage-T3 (D-0217): see [circuit] above. *)
  | Circuit of circuit

(* [c_id] is the FlatZinc builtin as written (`int_max`, `array_int_maximum`, ...), or ""
   for a constraint no FlatZinc item wrote (the `int_eq` tying a gcc copy, D-0146
   section 2). Two builtins can build one [cstr] (`int_max(x, y, z)` is
   [Array_int_maximum (z, [x; y])]), and only the end-to-end contract tells them apart,
   because its translator writes a different cake keyword for each (the `--e2e` prefix
   derived from cake_pb_cp's verified .opb, M14-e2e-verification-T3b, D-0188 section
   3.1). Nothing else reads it. *)
type constr = { k : cstr; c_pos : Pos.t; c_id : string }

(* The search strategies docs/SPEC.md 3.4 admits, one constructor each (search
   annotations honoured since M7-T2; `smallest`, `largest`, `indomain_split` and
   `indomain_median` added by M7-T9). A strategy that is NOT here is refused by
   [Builder.search_of_annot]; there is no catch-all arm on either of these types anywhere,
   deliberately, because a catch-all is how an unsupported strategy becomes a wrong search
   instead of a refusal.

   [Anti_first_fail] is the LARGEST current domain first, ties broken by [First_fail]'s
   rule. FlatZinc's bare `indomain` has no constructor of its own: it means
   ascending-value assignment, which is [Indomain_min]'s branching exactly, so the
   builder maps the spelling onto it rather than adding a synonym here. Both came from
   D-0083 (M7-T19), which removed the corpus's last front-end refusals of this kind. *)
type var_choice = Input_order | First_fail | Anti_first_fail | Smallest | Largest
type val_choice = Indomain_min | Indomain_max | Indomain_split | Indomain_median
type search = Int_search of int list * var_choice * val_choice | Seq of search list
type objective = Satisfy | Minimize of operand | Maximize of operand

(* How the values of an output item are to be *written*. SPEC 2.2 prints a `bool` as
   false/true and an integer as a decimal, and the only thing that says which is the
   declaration the `output_var` / `output_array` annotation sits on — an [operand] cannot
   say: [Const 1] is the same word for `1` and for `true`, and the builder folds a bool
   parameter to [Const 1] while resolving names.

   So the type travels *with the output item*, recorded by the builder from the
   declaration's base type at the moment the item is created. It is not re-derived at
   print time from the operand (impossible) nor from the referenced variable's domain
   (possible for [Var], but then [Const] would still have nowhere to get it from, and the
   two cases would print by two different rules). One declaration, one type, one rule. *)
type out_ty = Obool | Oint

(* What SPEC 2.2 has to print. Arrays keep their index ranges so the standard FlatZinc
   `array1d(1..2, [...])` output can be reproduced, and carry a single [out_ty]: an
   array declaration has one base type, so all its elements print the same way. *)
type output_item =
  | Out_var of string * out_ty * operand
  | Out_array of string * (int * int) list * out_ty * operand list

type t = {
  vars : var array;
  constraints : constr list;
  objective : objective;
  search : search list; (* [] means: use the default of SPEC 3.4 *)
  output : output_item list;
}

let nvars t = Array.length t.vars
let var t i = t.vars.(i)

let find_var t name =
  let n = Array.length t.vars in
  let rec go i =
    if i >= n then None
    else if String.equal t.vars.(i).v_name name then Some i
    else go (i + 1)
  in
  go 0

let string_of_domain = function
  | Dbool -> "bool"
  | Drange (l, u) -> Printf.sprintf "%d..%d" l u
  | Dset ns -> "{" ^ String.concat "," (List.map string_of_int ns) ^ "}"

let string_of_operand t = function
  | Const n -> string_of_int n
  | Var i ->
      if i >= 0 && i < Array.length t.vars then t.vars.(i).v_name
      else Printf.sprintf "<var %d>" i

let string_of_terms t terms =
  String.concat " + "
    (List.map
       (fun (c, i) -> Printf.sprintf "%d*%s" c (string_of_operand t (Var i)))
       terms)

let string_of_cstr t = function
  | Int_lin_le (ts, r) -> Printf.sprintf "%s <= %d" (string_of_terms t ts) r
  | Int_lin_eq (ts, r) -> Printf.sprintf "%s = %d" (string_of_terms t ts) r
  | Int_lin_ne (ts, r) -> Printf.sprintf "%s != %d" (string_of_terms t ts) r
  | Int_le (a, b) ->
      Printf.sprintf "%s <= %s" (string_of_operand t a) (string_of_operand t b)
  | Int_lt (a, b) ->
      Printf.sprintf "%s < %s" (string_of_operand t a) (string_of_operand t b)
  | Int_eq (a, b) ->
      Printf.sprintf "%s = %s" (string_of_operand t a) (string_of_operand t b)
  | Int_ne (a, b) ->
      Printf.sprintf "%s != %s" (string_of_operand t a) (string_of_operand t b)
  | Bool_clause (ps, ns) ->
      Printf.sprintf "bool_clause([%s], [%s])"
        (String.concat ", " (List.map (string_of_operand t) ps))
        (String.concat ", " (List.map (string_of_operand t) ns))
  | Array_bool_or (xs, r) ->
      Printf.sprintf "%s <-> or([%s])" (string_of_operand t r)
        (String.concat ", " (List.map (string_of_operand t) xs))
  | Array_bool_and (xs, r) ->
      Printf.sprintf "%s <-> and([%s])" (string_of_operand t r)
        (String.concat ", " (List.map (string_of_operand t) xs))
  | Bool2int (b, x) ->
      Printf.sprintf "%s = bool2int(%s)" (string_of_operand t x) (string_of_operand t b)
  | Bool_eq (a, b) ->
      Printf.sprintf "%s <-> %s" (string_of_operand t a) (string_of_operand t b)
  | Bool_not (a, b) ->
      Printf.sprintf "%s <-> not %s" (string_of_operand t a) (string_of_operand t b)
  | Int_lin_le_reif (ts, rhs, r) ->
      Printf.sprintf "%s <-> (%s <= %d)" (string_of_operand t r) (string_of_terms t ts)
        rhs
  | Int_le_reif (a, b, r) ->
      Printf.sprintf "%s <-> (%s <= %s)" (string_of_operand t r) (string_of_operand t a)
        (string_of_operand t b)
  | Int_eq_reif (a, b, r) ->
      Printf.sprintf "%s <-> (%s = %s)" (string_of_operand t r) (string_of_operand t a)
        (string_of_operand t b)
  | Int_ne_reif (a, b, r) ->
      Printf.sprintf "%s <-> (%s != %s)" (string_of_operand t r) (string_of_operand t a)
        (string_of_operand t b)
  | Int_times (a, b, c, _) ->
      Printf.sprintf "%s = %s * %s" (string_of_operand t c) (string_of_operand t a)
        (string_of_operand t b)
  | Int_div (a, b, c, _) ->
      Printf.sprintf "%s = %s div %s" (string_of_operand t c) (string_of_operand t a)
        (string_of_operand t b)
  | Int_abs (a, c, _) ->
      Printf.sprintf "%s = |%s|" (string_of_operand t c) (string_of_operand t a)
  | All_different xs ->
      Printf.sprintf "all_different([%s])"
        (String.concat ", " (List.map (string_of_operand t) xs))
  | Global_cardinality (xs, cover, counts) ->
      Printf.sprintf "global_cardinality([%s], [%s], [%s])"
        (String.concat ", " (List.map (string_of_operand t) xs))
        (String.concat ", " (List.map string_of_int (Array.to_list cover)))
        (String.concat ", " (List.map (string_of_operand t) counts))
  | Array_int_maximum (m, xs) ->
      Printf.sprintf "%s = max([%s])" (string_of_operand t m)
        (String.concat ", " (List.map (string_of_operand t) xs))
  | Array_int_minimum (m, xs) ->
      Printf.sprintf "%s = min([%s])" (string_of_operand t m)
        (String.concat ", " (List.map (string_of_operand t) xs))
  | Cumulative (ss, ds, rs, cap) ->
      let ints a = String.concat ", " (List.map string_of_int (Array.to_list a)) in
      Printf.sprintf "cumulative([%s], [%s], [%s], %d)"
        (String.concat ", " (List.map (string_of_operand t) ss))
        (ints ds) (ints rs) cap
  | Array_int_element (i, vs, c) ->
      Printf.sprintf "%s = [%s][%s]" (string_of_operand t c)
        (String.concat ", " (List.map string_of_int (Array.to_list vs)))
        (string_of_operand t i)
  | Regular r ->
      Printf.sprintf "regular([%s], Q = %d, from %d, F = [%s])"
        (String.concat ", " (List.map (string_of_operand t) r.r_xs))
        r.r_nq r.r_q0
        (String.concat ", " (List.map string_of_int (Array.to_list r.r_final)))
  | Inverse iv ->
      Printf.sprintf "inverse([%s] from %d, [%s] from %d)"
        (String.concat ", " (List.map (string_of_operand t) iv.inv_f))
        iv.inv_fmin
        (String.concat ", " (List.map (string_of_operand t) iv.inv_g))
        iv.inv_gmin
  | Member mb ->
      Printf.sprintf "member([%s], %s)"
        (String.concat ", " (List.map (string_of_operand t) mb.mem_x))
        (string_of_operand t mb.mem_y)
  | Table tb ->
      Printf.sprintf "table([%s], %d tuples)"
        (String.concat ", " (List.map (string_of_operand t) tb.tab_x))
        (List.length tb.tab_s)
  | Circuit c ->
      Printf.sprintf "circuit([%s] from %d, positions [%s])"
        (String.concat ", " (List.map (string_of_operand t) c.cir_x))
        c.cir_root
        (String.concat ", " (List.map (string_of_operand t) c.cir_pos))

let to_string t =
  let b = Buffer.create 256 in
  Array.iter
    (fun v ->
      Buffer.add_string b
        (Printf.sprintf "var %s: %s\n" (string_of_domain v.v_dom) v.v_name))
    t.vars;
  List.iter
    (fun c ->
      Buffer.add_string b (Printf.sprintf "constraint %s\n" (string_of_cstr t c.k)))
    t.constraints;
  Buffer.add_string b
    (match t.objective with
    | Satisfy -> "solve satisfy\n"
    | Minimize o -> Printf.sprintf "solve minimize %s\n" (string_of_operand t o)
    | Maximize o -> Printf.sprintf "solve maximize %s\n" (string_of_operand t o));
  Buffer.contents b

(* ------------------------------------------------------- independent solution check *)

(* I-S1: "Every solution printed satisfies every constraint — re-checked independently by
   [Model.check_assignment], not by trusting the propagators."

   This is the oracle, so it is written to be *obviously* right rather than fast or
   clever. It re-reads the model the front end built and re-evaluates it from scratch:
   no domain store, no propagator, no encoding, nothing the solver also uses. The moment
   it shares code with the engine it stops being independent and starts agreeing with the
   engine's bugs.

   What follows from that:

   - It evaluates **every** constraint kind [cstr] has, and the [holds] match below is
     deliberately exhaustive rather than ending in a catch-all: adding a constructor
     without teaching the oracle about it is then a compile error instead of a
     constraint family the oracle silently reports as satisfied. That is not a
     hypothetical -- the rule was written when [Int_lin_ne] and [Int_ne] had no
     propagator, so a hole here would have been a hole exactly where the solver already
     had one, and the Boolean builtins of milestone M2 were added to this match in the
     same commit as their propagators for the same reason.
   - Booleans are checked as Booleans. [truth] refuses a value that is neither 0 nor 1
     rather than treating everything non-zero as true: a `var bool` holding 2 means the
     store or a propagator is broken, and answering "satisfied" there would launder the
     bug into a plausible-looking solution, which is the one thing I-S1 exists to stop.
     lib/flatzinc/output.ml's [bool_string] refuses the same value for the same reason.
   - It shares no arithmetic with the Boolean propagators, because there is none to
     share: no Boolean builtin multiplies.
   - **The linear sum is evaluated exactly, in arbitrary precision (M1-T33).** An
     independent check that shares a failure mode with its subject is not independent,
     and I-S1's whole worth is that independence. The sum used to be
     `List.fold_left (fun acc (c, i) -> acc + (c * values.(i))) 0`, i.e. the same
     wrapping `+` and `*` as [lib/core/prop/linear.ml] and [lib/proof/encoding.ml]. On
     D-0029's overflow class (a sum that wraps silently, so that a propagator prunes on a
     wrong bound) that oracle agreed with the bug -- and it agreed with it *because* the
     two computed the same wrong product, which is the one failure mode an independent
     check must not have. The compile-time cap on declared domains (M1-T23,
     lib/core/checked.ml) means the native version cannot overflow on any model the
     front end accepts today, so this was not a live defect; it was the oracle's value
     that was wrong.

     [Exact] below is written here rather than taken from [Baguette_core.Checked] on
     purpose. [Checked] is what the propagators and the .opb expansion use; sharing it
     would put the oracle back inside its subject's arithmetic, just at a different
     level. It is also a different answer to a different question: [Checked] *detects*
     overflow and raises, so it can only ever say "I cannot evaluate this"; [Exact]
     has no overflow to detect and simply returns the right number, which is what an
     oracle asked "does this assignment satisfy the model" has to be able to do.

     What it is now independent of: OCaml's native integer width. No sum, product or
     comparison below can wrap, so no wrapped product in a propagator or in an .opb row
     can be confirmed by this function.

     What it still shares, stated because the residue matters more than the claim:
       * **The model.** It re-reads the same [Model.t] the compiler read. A coefficient
         the *builder* got wrong, or a term list it folded wrongly, is re-checked as
         written and agreed with. Exactness begins at this function's own arithmetic,
         not at the front end's.
       * **The indexing.** It is handed [values] indexed the same way the printer
         indexes it, so a permutation of variables is invisible to it -- the reason
         test/unit/test_compile.ml asserts [Var.of_int i = Model.var m i] directly.
       * **The answer's existence.** On `=====UNSATISFIABLE=====` there is no
         assignment for it to check at all (D-0029). I-S1 guards SAT answers only;
         UNSAT is guarded by the proof, not by this.
   - It checks the *declared* domains too, not only the constraints. A solution that
     assigns 7 to a `var 1..3` violates the model just as surely as one that breaks a
     linear constraint, and a bug in the store is more likely to produce the former. *)

(* Exact integer arithmetic, sign and magnitude, base 2^30 little-endian.

   Deliberately small and deliberately local: it exists to evaluate `sum a_i v_i` and
   compare it with a right-hand side, and it does nothing else. Base 2^30 is chosen so
   that the inner product of [mul] -- one limb times one limb, plus an accumulator limb,
   plus a carry -- stays below 2^62 and therefore cannot itself wrap on OCaml's 63-bit
   [int]; that bound is asserted as a test rather than left as a comment.

   [of_int] never negates its argument, because [min_int] has no negation: it takes the
   sign first and builds the magnitude with [abs (n mod base)], whose operand is strictly
   between -base and 0 and so always has one. That is the same trap D-0029 records
   [Checked.ceildiv] falling into from the other side. *)
module Exact = struct
  let bits = 30
  let base = 1 lsl bits
  let mask = base - 1

  (* [mag] is little-endian with no leading zero limb; [sign] is -1, 0 or 1, and is 0
     exactly when [mag] is empty. *)
  type t = { sign : int; mag : int array }

  let zero = { sign = 0; mag = [||] }

  let normalise sign mag =
    let n = ref (Array.length mag) in
    while !n > 0 && mag.(!n - 1) = 0 do
      decr n
    done;
    if !n = 0 then zero else { sign; mag = Array.sub mag 0 !n }

  let of_int n =
    if n = 0 then zero
    else
      let sign = if n < 0 then -1 else 1 in
      let limbs = ref [] in
      let k = ref n in
      while !k <> 0 do
        limbs := abs (!k mod base) :: !limbs;
        k := !k / base
      done;
      normalise sign (Array.of_list (List.rev !limbs))

  let cmp_mag a b =
    let la = Array.length a and lb = Array.length b in
    if la <> lb then Stdlib.compare la lb
    else
      let rec go i =
        if i < 0 then 0
        else if a.(i) <> b.(i) then Stdlib.compare a.(i) b.(i)
        else go (i - 1)
      in
      go (la - 1)

  let add_mag a b =
    let la = Array.length a and lb = Array.length b in
    let n = Stdlib.max la lb + 1 in
    let r = Array.make n 0 in
    let carry = ref 0 in
    for i = 0 to n - 1 do
      let s = (if i < la then a.(i) else 0) + (if i < lb then b.(i) else 0) + !carry in
      r.(i) <- s land mask;
      carry := s lsr bits
    done;
    r

  (* Requires |a| >= |b|, which every caller establishes with [cmp_mag] first. *)
  let sub_mag a b =
    let la = Array.length a and lb = Array.length b in
    let r = Array.make la 0 in
    let borrow = ref 0 in
    for i = 0 to la - 1 do
      let s = a.(i) - (if i < lb then b.(i) else 0) - !borrow in
      if s < 0 then (
        r.(i) <- s + base;
        borrow := 1)
      else (
        r.(i) <- s;
        borrow := 0)
    done;
    r

  let add x y =
    if x.sign = 0 then y
    else if y.sign = 0 then x
    else if x.sign = y.sign then normalise x.sign (add_mag x.mag y.mag)
    else
      let c = cmp_mag x.mag y.mag in
      if c = 0 then zero
      else if c > 0 then normalise x.sign (sub_mag x.mag y.mag)
      else normalise y.sign (sub_mag y.mag x.mag)

  let mul x y =
    if x.sign = 0 || y.sign = 0 then zero
    else
      let la = Array.length x.mag and lb = Array.length y.mag in
      let r = Array.make (la + lb) 0 in
      for i = 0 to la - 1 do
        let carry = ref 0 in
        for j = 0 to lb - 1 do
          let cur = r.(i + j) + (x.mag.(i) * y.mag.(j)) + !carry in
          r.(i + j) <- cur land mask;
          carry := cur lsr bits
        done;
        let k = ref (i + lb) in
        while !carry <> 0 do
          let cur = r.(!k) + !carry in
          r.(!k) <- cur land mask;
          carry := cur lsr bits;
          incr k
        done
      done;
      normalise (x.sign * y.sign) r

  let compare x y =
    if x.sign <> y.sign then Stdlib.compare x.sign y.sign
    else if x.sign >= 0 then cmp_mag x.mag y.mag
    else cmp_mag y.mag x.mag

  (* The worst intermediate [mul] can produce, as a plain [int]. Exposed so that the
     "cannot itself wrap" claim in this module's header is a checked assertion in
     test/unit/test_output.ml and not a comment nobody re-derives. *)
  let widest_mul_intermediate = mask + (mask * mask) + mask
end

let in_domain dom v =
  match dom with
  | Dbool -> v = 0 || v = 1
  | Drange (l, u) -> l <= v && v <= u
  | Dset ns -> List.mem v ns

let check_assignment (t : t) (values : int array) : bool =
  let n = Array.length t.vars in
  if Array.length values <> n then
    invalid_arg
      (Printf.sprintf "Model.check_assignment: expected %d values, got %d" n
         (Array.length values));
  let value = function Const c -> c | Var i -> values.(i) in
  (* Exact (M1-T33), so the oracle cannot confirm a wrapped product. See the header. *)
  let sum terms =
    List.fold_left
      (fun acc (c, i) ->
        Exact.add acc (Exact.mul (Exact.of_int c) (Exact.of_int values.(i))))
      Exact.zero terms
  in
  let sum_cmp terms rhs = Exact.compare (sum terms) (Exact.of_int rhs) in
  (* A Boolean operand, read as a Boolean. See the header on why a third value is an
     error and not a falsehood. *)
  let truth op =
    match value op with
    | 0 -> false
    | 1 -> true
    | n ->
        invalid_arg
          (Printf.sprintf
             "Model.check_assignment: a Boolean operand has the non-Boolean value %d" n)
  in
  (* Each auxiliary Boolean against its own definition: `x_sign <-> x >= 0` and
     `b_v <-> y >= v`. [Int_abs] passes its single operand for both, so its (empty)
     [y_ge] is walked over no values at all. *)
  (* [m] is the multiplicand of a [Binary] split's products: int_times's first operand,
     int_div's quotient (D-0276). Each bit is the binary digit of y - base it stands for,
     each product t_j * m, the sign of y its sign. *)
  let aux_holds ~m x y (aux : aux) =
    (match aux.x_sign with None -> true | Some b -> truth (Var b) = (value x >= 0))
    && List.for_all (fun (v, b) -> truth (Var b) = (value y >= v)) aux.y_ge
    &&
    match aux.split with
    | Values -> true
    | Binary { base; bits; prods; y_sign } -> (
        let d = value y - base in
        d >= 0
        && List.for_all
             (fun (j, t) -> truth (Var t) = ((d lsr j) land 1 = 1))
             (List.mapi (fun j t -> (j, t)) bits)
        && List.for_all2
             (fun t w -> value (Var w) = if truth (Var t) then value m else 0)
             (if prods = [] then [] else bits)
             prods
        && match y_sign with None -> true | Some s -> truth (Var s) = (value y >= 0))
  in
  let holds (c : constr) =
    match c.k with
    | Int_lin_le (ts, rhs) -> sum_cmp ts rhs <= 0
    | Int_lin_eq (ts, rhs) -> sum_cmp ts rhs = 0
    | Int_lin_ne (ts, rhs) -> sum_cmp ts rhs <> 0
    | Int_le (a, b) -> value a <= value b
    | Int_lt (a, b) -> value a < value b
    | Int_eq (a, b) -> value a = value b
    | Int_ne (a, b) -> value a <> value b
    (* The Boolean builtins (M2), written from the FlatZinc definition of each and
       from nothing in lib/core/prop/: a disjunction is a disjunction, and the two
       reified forms are re-evaluated as the equivalences they are, in both
       directions. An empty [xs] is the identity of its connective -- `or([])` is
       false and `and([])` is true -- which [List.exists] and [List.for_all] already
       give, so there is no empty-array case to get wrong. *)
    | Bool_clause (ps, ns) ->
        List.exists truth ps || List.exists (fun o -> not (truth o)) ns
    | Array_bool_or (xs, r) -> truth r = List.exists truth xs
    | Array_bool_and (xs, r) -> truth r = List.for_all truth xs
    | Bool2int (b, x) -> value x = if truth b then 1 else 0
    | Bool_eq (a, b) -> truth a = truth b
    | Bool_not (a, b) -> truth a <> truth b
    (* The reified forms (M3): each re-evaluated as the equivalence it is, in both
       directions, from the FlatZinc definition and from nothing in lib/core/prop/. *)
    | Int_lin_le_reif (ts, rhs, r) -> truth r = (sum_cmp ts rhs <= 0)
    | Int_le_reif (a, b, r) -> truth r = (value a <= value b)
    | Int_eq_reif (a, b, r) -> truth r = (value a = value b)
    | Int_ne_reif (a, b, r) -> truth r = (value a <> value b)
    (* The arithmetic family (M4). Written from docs/SPEC.md 2.1 and from nothing in
       lib/core/prop/, which is the discipline this whole function is built on -- see the
       header. In particular it does NOT call [Baguette_core.Arith.is_in_relation],
       although the roadmap row for M4-T4b (the arithmetic propagators) proposed one
       shared predicate: that predicate is the solver's, it computes its product with
       [Checked] (the propagators' own arithmetic), and a shared product is exactly the
       shape of agreement D-0029 was about and that the [Exact] note above refuses. The
       anti-drift guarantee the row wanted is kept by test, not by sharing: test_prop.ml
       enumerates small boxes and asserts the two agree on every triple.

       The multiplication goes through [Exact], so it cannot wrap. Division and
       absolute value cannot overflow at any value the declared-bound cap admits
       (|min_int| is the one exception and [Checked.bound_fits] refuses it), so they
       are written natively -- [Stdlib.(/)] truncates toward zero, which is exactly
       what SPEC 2.1 and D-0033 require, and [Stdlib.(mod)] is not consulted at all
       here because the quotient alone decides the relation.

       The auxiliary Booleans are checked too, against their own definitions. They are
       ordinary variables of the model by the time a solution is printed, and a
       solution that assigned one of them a value its definition forbids would mean
       the decomposition and the store had parted company. *)
    | Int_times (a, b, c, aux) ->
        Exact.(compare (mul (of_int (value a)) (of_int (value b))) (of_int (value c))) = 0
        && aux_holds ~m:a a b aux
    | Int_div (a, b, c, aux) ->
        value b <> 0 && value a / value b = value c && aux_holds ~m:c a b aux
    | Int_abs (a, c, aux) -> value c = abs (value a) && aux_holds ~m:a a a aux
    (* all_different (M4-T1), the relation itself: no pair of operands shares a value.
       Written as the quadratic scan and not as a sorted-list or hashtable test, because
       the oracle is written to be obviously right (see the header) and because a scope
       this small is not where the solver's time goes. *)
    | All_different xs ->
        let vs = List.map value xs in
        let rec distinct = function
          | [] -> true
          | v :: rest -> (not (List.mem v rest)) && distinct rest
        in
        distinct vs
    (* global_cardinality (M7-T16), the relation as SPEC 2.1 states it: a tally per cover
       value, compared against that position's count. Written as the obvious scan for
       [All_different]'s reason -- this is the oracle, so it is written to be obviously
       right. *)
    | Global_cardinality (xs, cover, counts) ->
        let vs = List.map value xs in
        List.for_all2
          (fun cv cnt -> List.length (List.filter (fun v -> v = cv) vs) = value cnt)
          (Array.to_list cover) counts
    (* cumulative (M4-T10), the relation as std's fzn_cumulative states it: a task with a
       zero duration or a zero resource uses nothing, and the load at every task's start
       (where the maximum is reached) is within the capacity; with no array at all the
       constraint is true, with one it also asks cap >= 0. *)
    | Cumulative (ss, ds, rs, cap) ->
        let tasks =
          List.filteri
            (fun i _ -> ds.(i) > 0 && rs.(i) > 0)
            (List.mapi (fun i s -> (value s, ds.(i), rs.(i))) ss)
        in
        let load t =
          List.fold_left
            (fun acc (s, d, r) -> if s <= t && t < s + d then acc + r else acc)
            0 tasks
        in
        (ss = [] || cap >= 0) && List.for_all (fun (s, _, _) -> load s <= cap) tasks
    (* maximum / minimum (M4-T9), the relation as written: m is one of the values and none
       exceeds it (resp. is below it). An empty array has no maximum, so it is never
       satisfied -- the front end refuses one before it gets here. *)
    | Array_int_maximum (m, xs) ->
        xs <> [] && value m = List.fold_left (fun a x -> max a (value x)) min_int xs
    | Array_int_minimum (m, xs) ->
        xs <> [] && value m = List.fold_left (fun a x -> min a (value x)) max_int xs
    (* element (M4-T3), the relation as SPEC 2.1 states it and not as
       lib/flatzinc/compile.ml posts it: the index is 1-based, it must land inside the
       array, and the selected constant must equal the result. The range test is written
       out rather than left to [Array.get]'s own bounds check, because an out-of-range
       index must make this return [false] and not raise. *)
    | Array_int_element (i, vs, c) ->
        let k = value i in
        k >= 1 && k <= Array.length vs && vs.(k - 1) = value c
    (* regular (M7-T28), the relation over the word AND the flags: the run is defined and
       ends in an accepting state, and exactly the run's states are set, one per layer. *)
    | Regular r -> (
        match regular_run r (List.map value r.r_xs) with
        | None -> false
        | Some states ->
            Array.mem (List.nth states (List.length states - 1)) r.r_final
            && List.for_all
                 (fun ok -> ok)
                 (List.mapi
                    (fun k f ->
                      let i = k / r.r_nq and q = (k mod r.r_nq) + 1 in
                      value f = if List.nth states i = q then 1 else 0)
                    r.r_flags))
    (* inverse (D-0151), the relation as std's fzn_inverse states it: every f_i is an
       index of g and g at it is i, and every g_j is an index of f and f at it is j. *)
    | Inverse iv ->
        let f = Array.of_list (List.map value iv.inv_f)
        and g = Array.of_list (List.map value iv.inv_g) in
        let nf = Array.length f and ng = Array.length g in
        let ok_f k =
          let j = f.(k) - iv.inv_gmin in
          j >= 0 && j < ng && g.(j) = iv.inv_fmin + k
        and ok_g k =
          let i = g.(k) - iv.inv_fmin in
          i >= 0 && i < nf && f.(i) = iv.inv_gmin + k
        in
        List.for_all ok_f (List.init nf Fun.id) && List.for_all ok_g (List.init ng Fun.id)
    (* member (D-0159), the relation over x, y AND the selectors: one selector is set and
       every set selector names a position equal to y (so y is one of the x). *)
    | Member mb ->
        let y = value mb.mem_y in
        List.length mb.mem_x = List.length mb.mem_b
        && List.exists (fun b -> value b = 1) mb.mem_b
        && List.for_all2 (fun x b -> value b = 0 || value x = y) mb.mem_x mb.mem_b
    (* table (D-0206), over x AND the selectors: one selector is set and every set
       selector's tuple is x. *)
    | Table tb ->
        let n = List.length tb.tab_x in
        let xv = Array.of_list (List.map value tb.tab_x) in
        Array.length tb.tab_t = n * List.length tb.tab_s
        && List.exists (fun s -> value s = 1) tb.tab_s
        && List.for_all
             (fun (k, s) ->
               value s = 0
               || Array.for_all Fun.id
                    (Array.init n (fun i -> xv.(i) = tb.tab_t.((k * n) + i))))
             (List.mapi (fun k s -> (k, s)) tb.tab_s)
    (* circuit (D-0217), over the successors AND the positions: walking from the root
       visits every node once and comes back, and the node reached after d steps has
       position d. *)
    | Circuit c ->
        let n = List.length c.cir_x in
        let xv = Array.of_list (List.map value c.cir_x) in
        let pv = Array.of_list (List.map value c.cir_pos) in
        let r = c.cir_root in
        let seen = Array.make n false in
        let rec walk node d =
          if d = n then node = r
          else
            let k = node - r in
            k >= 0 && k < n
            && (not seen.(k))
            && (k = 0 || pv.(k - 1) = d)
            &&
            (seen.(k) <- true;
             walk xv.(k) (d + 1))
        in
        n >= 2 && Array.length pv = n - 1 && walk r 0
  in
  let domains_ok =
    let ok = ref true in
    Array.iteri (fun i v -> if not (in_domain v.v_dom values.(i)) then ok := false) t.vars;
    !ok
  in
  domains_ok && List.for_all holds t.constraints
