(* The auxiliary Booleans of the arithmetic family (int_times, int_div and int_abs, added
   in M4-T4b): a SIGN Boolean `b <-> x >= 0` and a LADDER of Booleans `b_v <-> y >= v`
   over the second operand. lib/core/prop/arith.ml splits each constraint into cases over
   these Booleans, so every case is a linear row. This module is the one helper shared by
   the two readers that build a [Model.t]: lib/flatzinc/builder.ml and lib/scp/reader.ml,
   the reader of cake_pb_cp's .scp format (D-0230, task M23-inputs-T4).

   It was extracted from builder.ml VERBATIM, expressions included, because OCaml leaves
   the evaluation order of a record's fields and of a function's arguments unspecified:
   [div] below evaluates [ladder_bools y] and [sign_bool x] in whatever order the
   compiler gave the builder's text, and the variable numbering, so the proof, depends on
   it. The FlatZinc artefacts are byte-identical across the extraction (D-0230 section 5
   measures it).

   Why the auxiliaries exist, and why only the ones a row will use are created, is
   builder.ml's comment above [var_bounds] and lib/core/prop/arith.ml's header. The
   caller supplies the two things that differ between readers: how a variable's declared
   bounds are read ([bounds]) and how a fresh Boolean is made and named ([fresh]). *)

(* [name] and [where] are for one diagnostic only: the refusal of a ladder whose estimated
   heap cannot fit (D-0263, [Encoding.reserve]). [fresh_int lo hi] makes an integer
   auxiliary over [lo, hi], for the products of the binary split (D-0276). *)
type ctx = {
  bounds : int -> int * int;
  fresh : unit -> int;
  fresh_int : int -> int -> int;
  name : int -> string;
  where : unit -> string;
}

(* ------------------------------------------------- which case split (D-0276)

   BAGUETTE_ARITH_SPLIT=values|bits, read by bin/main.ml before the parse. [Values], the
   default, is D-0060's split, one guard Boolean and a group of rows per value of the case
   variable, and with it every byte of every artefact is what it was before D-0276.
   [Bits] gives a case variable y of declared width W = hi - lo the BINARY split instead
   when W = 1 or W > [!bits_above]:

     y = lo + sum_j 2^j t_j, t_j fresh Booleans (none when W = 1: t_0 = y - lo is affine),
     w_j = t_j * m, fresh integers over [min 0 lo_m, max 0 hi_m] (none when W = 1, where
     the product IS z - lo * x, or when m is a constant),

   with m int_times's other operand or int_div's quotient; lib/core/prop/arith.ml posts
   the McCormick rows of each product, the channel and the sum. It is k = [nbits W]
   Booleans and k integers instead of W Booleans, and its propagation is weaker for
   W >= 2 (D-0276 section 3), hence the threshold: a case variable of width 2 to
   [!bits_above] keeps the values split. int_div takes it above the threshold only (its
   product q * y is not a model variable, so W = 1 saves nothing there). The threshold is
   a ref so that bin/main.ml can lower it for small test models
   (BAGUETTE_ARITH_BITS_ABOVE, a TEST knob like BAGUETTE_ALLDIFF_T). *)
type split_mode = Values | Bits

let mode = ref Values
let default_bits_above = 1023
let bits_above = ref default_bits_above

(* The number of binary digits of [w] >= 1: the least k with 2^k > w. *)
let nbits w =
  let rec go k = if k >= 62 || 1 lsl k > w then k else go (k + 1) in
  go 1

(* Whether a case variable of declared width [w] takes the binary split. *)
let binary_for ~div w = !mode = Bits && ((w = 1 && not div) || w > !bits_above)

(* The Booleans t_0 .. t_(k-1) of a binary split of width [w] >= 2, low digit first, as a
   loop for the reason [ladder_bools] gives. The reservation is D-0263's, per digit. *)
let bit_bools ctx j w =
  let lo, hi = ctx.bounds j in
  let k = nbits w in
  Baguette_proof.Encoding.reserve ~what:(ctx.name j)
    ~why:"the binary case split of an int_times or int_div over it" ~where:ctx.where
    ~blo:lo ~bhi:hi ~units:k ~per_unit:Baguette_proof.Encoding.words_per_arith_case ();
  let acc = ref [] in
  for _ = 1 to k do
    acc := ctx.fresh () :: !acc
  done;
  List.rev !acc

(* The products w_j = t_j * m, one per bit, over the hull of 0 and m's declared domain.
   None for a constant m: there the product is c * t_j, a term. *)
let prod_ints ctx (m : Model.operand) bits =
  match m with
  | Model.Const _ -> []
  | Model.Var i ->
      let l, u = ctx.bounds i in
      let lo = Int.min 0 l and hi = Int.max 0 u in
      List.map (fun _ -> ctx.fresh_int lo hi) bits

(* `S <-> y >= 0` for int_div's binary split, when y's declared domain leaves it open. *)
let y_sign_bool ctx (y : Model.operand) =
  match y with
  | Model.Const _ -> None
  | Model.Var j ->
      let lo, hi = ctx.bounds j in
      if lo >= 0 || hi < 0 then None else Some (ctx.fresh ())

(* `b <-> x >= 0`, and only when the declared domain of x leaves the sign open. *)
let sign_bool ctx (x : Model.operand) =
  match x with
  | Model.Const _ -> None
  | Model.Var i ->
      let lo, hi = ctx.bounds i in
      if lo >= 0 || hi < 0 then None else Some (ctx.fresh ())

(* `b_v <-> y >= v` for every v strictly inside y's declared domain, smallest first.
   Written as a loop and not [List.init], because [List.init]'s evaluation order is
   unspecified and [fresh] has a side effect: a proof whose variable numbering
   changes between runs is a proof nobody can diff. *)
let ladder_bools ctx (y : Model.operand) =
  match y with
  | Model.Const _ -> []
  | Model.Var j ->
      let lo, hi = ctx.bounds j in
      (* D-0263: the case split costs a lower bound of [words_per_arith_case] live words
         per value of y, reserved here, before the first of its Booleans exists. *)
      Baguette_proof.Encoding.reserve ~what:(ctx.name j)
        ~why:"the case split of an int_times or int_div over it" ~where:ctx.where ~blo:lo
        ~bhi:hi
        ~units:(if hi - lo < 0 then max_int else hi - lo + 1)
        ~per_unit:Baguette_proof.Encoding.words_per_arith_case ();
      let acc = ref [] in
      for v = lo + 1 to hi do
        Baguette_proof.Deadline.tick 64 (* --time-limit in the parse, D-0263 *);
        acc := (v, ctx.fresh ()) :: !acc
      done;
      List.rev !acc

(* `int_times(x, y, z)`. With a constant second factor it is c*x = z, an ordinary linear
   equality, so it needs neither ladder nor sign and gets neither (as since M4).

   Otherwise the NARROWER operand goes second. The case split runs over the second
   operand, with one guard Boolean and two to four rows per value of its declared domain
   (lib/core/prop/arith.ml), and x * y = z is symmetric, so the split may pick the
   operand with fewer values. On the Challenge the shape that matters is
   `int_times(b, y, z)` with b in 0..1 and y up to 0..10000 (mapping, carpet-cutting):
   split over y it is 10 001 groups, split over b it is two. A tie keeps the order the
   model wrote, so a model whose operands are equally wide, or whose first is the wider,
   is posted exactly as before. Not done for int_div, which is not symmetric. This was
   the fix for the mapping instances in D-0134 section 10 (M8-bits-encoding-T3
   continuation). *)
let times ctx x y z =
  let width = function
    | Model.Const _ -> 0
    | Model.Var i ->
        let lo, hi = ctx.bounds i in
        hi - lo
  in
  let x, y = if width x < width y then (y, x) else (x, y) in
  let aux =
    match y with
    | Model.Const _ -> { Model.x_sign = None; y_ge = []; split = Model.Values }
    | Model.Var j when binary_for ~div:false (width y) ->
        (* D-0276: no sign Boolean, the McCormick rows need none. *)
        let base, _ = ctx.bounds j in
        let bits = if width y = 1 then [] else bit_bools ctx j (width y) in
        let prods = prod_ints ctx x bits in
        {
          Model.x_sign = None;
          y_ge = [];
          split = Model.Binary { base; bits; prods; y_sign = None };
        }
    | Model.Var _ ->
        let x_sign = sign_bool ctx x in
        { Model.x_sign; y_ge = ladder_bools ctx y; split = Model.Values }
  in
  Model.Int_times (x, y, z, aux)

(* `int_div(x, y, q)` keeps its sign split whatever the divisor is, because division
   rounds toward zero (D-0033, after SPEC 2.1), so the sign of x decides which way the
   quotient is truncated. It drops both auxiliaries only when both operands are constants
   and the quotient is a number. *)
let div ctx x y q =
  let wide =
    match y with
    | Model.Var j ->
        let lo, hi = ctx.bounds j in
        if binary_for ~div:true (hi - lo) then Some (j, hi - lo) else None
    | Model.Const _ -> None
  in
  let aux =
    match (x, y, wide) with
    | Model.Const _, Model.Const _, _ ->
        { Model.x_sign = None; y_ge = []; split = Model.Values }
    | _, _, Some (j, w) ->
        (* D-0276, in this order: the sign of x, the digits, the products, the sign of y. *)
        let x_sign = sign_bool ctx x in
        let base, _ = ctx.bounds j in
        let bits = bit_bools ctx j w in
        let prods = prod_ints ctx q bits in
        let y_sign = y_sign_bool ctx y in
        { Model.x_sign; y_ge = []; split = Model.Binary { base; bits; prods; y_sign } }
    | _ ->
        {
          Model.x_sign = sign_bool ctx x;
          y_ge = ladder_bools ctx y;
          split = Model.Values;
        }
  in
  Model.Int_div (x, y, q, aux)

(* `int_abs(x, z)`: z = |x|, with the sign of x split when its domain leaves it open. *)
let abs ctx x z =
  Model.Int_abs (x, z, { Model.x_sign = sign_bool ctx x; y_ge = []; split = Model.Values })
