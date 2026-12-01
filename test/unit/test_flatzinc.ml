(* Unit tests for the FlatZinc front end: lexing, parsing, model building.

   Two halves:

   1. the five real models in test/models/ are parsed and the resulting Model.t is
      asserted on in full — variables, domains, constraints, objective, output;
   2. rejection cases, each asserting that the diagnostic says the right thing *and*
      carries a line/column. SPEC 2.1 makes two of these normative: a `var int` with no
      declared domain must be rejected, and an unsupported builtin must be named in the
      error rather than silently skipped. *)

module F = Baguette_flatzinc

(* M1-T53: the inner heap guard. test_prop.exe is the binary that reached 14.9 GB RSS on
   2026-09-16 and had to be killed by hand, so a guard that covered only test_output and
   test_compile would have missed the one incident it exists to prevent. `ulimit -v` stays
   the outer backstop -- see mem_guard.ml's header for what this cannot see. *)
let () = Mem_guard.install ()

(* D-0201: this suite was written against the ORDER encoding -- its scenes name x_ge_v
   rungs, ladder rows and order-encoding counts -- which stopped being the default when
   D-0199 made it `--bits-above 0`. Pinned before any test runs, so every scene keeps the
   encoding it was measured on; a bits test sets its own W and restores this one. *)
let () =
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = None })

module M = F.Model

let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

let check_str name ~expected ~actual =
  if String.equal expected actual then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n       expected: %s\n       actual:   %s\n" name expected
      actual)

let contains ~needle haystack =
  let n = String.length needle and h = String.length haystack in
  if n = 0 then true
  else
    let found = ref false in
    for i = 0 to h - n do
      if (not !found) && String.equal (String.sub haystack i n) needle then found := true
    done;
    !found

(* ------------------------------------------------------------------ locating models *)

let rec find_up dir marker depth =
  if depth <= 0 then None
  else if Sys.file_exists (Filename.concat dir marker) then Some dir
  else
    let parent = Filename.dirname dir in
    if String.equal parent dir then None else find_up parent marker (depth - 1)

let models_dir =
  let marker = Filename.concat "test" (Filename.concat "models" "trivial_sat.fzn") in
  let from_cwd = find_up (Sys.getcwd ()) marker 12 in
  let root =
    match from_cwd with
    | Some d -> Some d
    | None -> find_up (Filename.dirname Sys.executable_name) marker 12
  in
  match root with
  | Some d -> Some (Filename.concat d (Filename.concat "test" "models"))
  | None -> None

let model_path name =
  match models_dir with
  | Some d -> Filename.concat d (name ^ ".fzn")
  | None -> failwith "test/models not found"

(* ------------------------------------------------------------------------- helpers *)

let kinds (m : M.t) = List.map (fun (c : M.constr) -> c.M.k) m.M.constraints
let doms (m : M.t) = Array.to_list (Array.map (fun (v : M.var) -> v.M.v_dom) m.M.vars)
let names (m : M.t) = Array.to_list (Array.map (fun (v : M.var) -> v.M.v_name) m.M.vars)

let load name =
  try Ok (F.Builder.of_file (model_path name)) with
  | F.Error.Error e -> Error (F.Error.to_string e)
  | Failure msg -> Error msg

let with_model name f =
  match load name with
  | Ok m -> f m
  | Error msg ->
      incr failures;
      Printf.printf "FAIL %s: front end rejected the model: %s\n" name msg

(* A rejection case: [src] must fail, the message must mention every string in [needles],
   and the reported position must be on [line]. *)
let reject name ~src ~line ~needles =
  match F.Error.catch (fun () -> F.Builder.of_string ~file:"<test>" src) with
  | Ok _ ->
      incr failures;
      Printf.printf "FAIL %s: expected a rejection, the model was accepted\n" name
  | Error (e : F.Error.t) ->
      let msg = F.Error.to_string e in
      let missing = List.filter (fun s -> not (contains ~needle:s msg)) needles in
      if missing <> [] then (
        incr failures;
        Printf.printf "FAIL %s: message does not mention %s\n       message: %s\n" name
          (String.concat ", " (List.map (Printf.sprintf "%S") missing))
          msg)
      else if e.F.Error.pos.F.Pos.line <> line then (
        incr failures;
        Printf.printf
          "FAIL %s: expected the error on line %d, got line %d\n       message: %s\n" name
          line e.F.Error.pos.F.Pos.line msg)
      else if e.F.Error.pos.F.Pos.col <= 0 then (
        incr failures;
        Printf.printf "FAIL %s: error carries no column\n       message: %s\n" name msg)
      else Printf.printf "ok   %s (%s)\n" name (F.Pos.to_string e.F.Error.pos)

(* ============================================================ the five shipped models *)

let test_trivial_sat () =
  with_model "trivial_sat" (fun m ->
      check "trivial_sat: one variable" (M.nvars m = 1);
      check "trivial_sat: names" (names m = [ "x" ]);
      check "trivial_sat: domain 1..3" (doms m = [ M.Drange (1, 3) ]);
      check "trivial_sat: int_le(x, 2)" (kinds m = [ M.Int_le (M.Var 0, M.Const 2) ]);
      check "trivial_sat: satisfy" (m.M.objective = M.Satisfy);
      check "trivial_sat: output x" (m.M.output = [ M.Out_var ("x", M.Oint, M.Var 0) ]);
      check "trivial_sat: no search annotation" (m.M.search = []))

let test_trivial_unsat () =
  with_model "trivial_unsat" (fun m ->
      check "trivial_unsat: one variable" (M.nvars m = 1);
      check "trivial_unsat: domain 1..3" (doms m = [ M.Drange (1, 3) ]);
      check "trivial_unsat: int_le(x, 0)" (kinds m = [ M.Int_le (M.Var 0, M.Const 0) ]))

let test_lin_sat () =
  with_model "lin_sat" (fun m ->
      (* `coeffs` is a parameter array: it must not become a solver variable. *)
      check "lin_sat: two variables" (M.nvars m = 2);
      check "lin_sat: names" (names m = [ "x"; "y" ]);
      check "lin_sat: domains 0..5" (doms m = [ M.Drange (0, 5); M.Drange (0, 5) ]);
      check "lin_sat: constraints"
        (kinds m = [ M.Int_lin_le ([ (1, 0); (2, 1) ], 6); M.Int_lt (M.Var 1, M.Var 0) ]);
      check "lin_sat: output x and y"
        (m.M.output
        = [ M.Out_var ("x", M.Oint, M.Var 0); M.Out_var ("y", M.Oint, M.Var 1) ]))

let test_lin_unsat () =
  with_model "lin_unsat" (fun m ->
      check "lin_unsat: two variables" (M.nvars m = 2);
      check "lin_unsat: negative coefficients survive"
        (kinds m
        = [
            M.Int_lin_le ([ (1, 0); (1, 1) ], 3); M.Int_lin_le ([ (-1, 0); (-1, 1) ], -8);
          ]))

let test_ne_sat () =
  with_model "ne_sat" (fun m ->
      check "ne_sat: two variables" (M.nvars m = 2);
      check "ne_sat: domains 1..2" (doms m = [ M.Drange (1, 2); M.Drange (1, 2) ]);
      check "ne_sat: constraints"
        (kinds m = [ M.Int_ne (M.Var 0, M.Var 1); M.Int_lt (M.Var 0, M.Var 1) ]))

(* ==================================================== the rest of the SPEC 2.1 subset *)

let kitchen_sink =
  "% a line comment\n\
   /* a block\n\
   comment */\n\
   predicate my_pred(var int: a, array [int] of var int: b);\n\
   int: n = 3;\n\
   bool: flag = true;\n\
   array [1..3] of int: w = [1, -2, n];\n\
   var bool: b1;\n\
   var {1, 3, 5}: s :: output_var;\n\
   array [1..2] of var 0..4: xs :: output_array([1..2]);\n\
   var 0..9: obj :: output_var;\n\
   constraint int_lin_eq(w, [xs[1], xs[2], obj], 4);\n\
   constraint int_ne(s, 3);\n\
   solve :: int_search([obj], first_fail, indomain_min, complete) minimize obj;\n"

let test_kitchen_sink () =
  match F.Error.catch (fun () -> F.Builder.of_string ~file:"<sink>" kitchen_sink) with
  | Error e ->
      incr failures;
      Printf.printf "FAIL kitchen sink: %s\n" (F.Error.to_string e)
  | Ok m ->
      check "sink: five variables (parameters are not variables)" (M.nvars m = 5);
      check "sink: array elements get indexed names"
        (names m = [ "b1"; "s"; "xs[1]"; "xs[2]"; "obj" ]);
      check "sink: var bool domain" (List.hd (doms m) = M.Dbool);
      check "sink: set domain" (List.nth (doms m) 1 = M.Dset [ 1; 3; 5 ]);
      check "sink: array element domains"
        (List.nth (doms m) 2 = M.Drange (0, 4) && List.nth (doms m) 3 = M.Drange (0, 4));
      check "sink: parameter array is substituted into the coefficients"
        (kinds m
        = [ M.Int_lin_eq ([ (1, 2); (-2, 3); (3, 4) ], 4); M.Int_ne (M.Var 1, M.Const 3) ]
        );
      check "sink: minimize objective" (m.M.objective = M.Minimize (M.Var 4));
      check "sink: search annotation honoured"
        (m.M.search = [ M.Int_search ([ 4 ], M.First_fail, M.Indomain_min) ]);
      check "sink: output items in declaration order"
        (m.M.output
        = [
            M.Out_var ("s", M.Oint, M.Var 1);
            M.Out_array ("xs", [ (1, 2) ], M.Oint, [ M.Var 2; M.Var 3 ]);
            M.Out_var ("obj", M.Oint, M.Var 4);
          ])

(* M7-T27 (d), D-0128: the lexer reads through a window and a token may straddle its
   edge. The default window is 64 KiB, so nothing in this file crosses it; every width
   from 2 to 17 does, at every offset, and the front end's answer -- the Model.t, or the
   error with its position -- must not depend on where the edges fall. *)
let test_window_straddle () =
  let through window src =
    F.Error.catch (fun () -> F.Builder.of_string ~file:"<w>" ?window src)
  in
  let same name src =
    let reference = through None src in
    let differs =
      List.filter
        (fun w ->
          match (reference, through (Some w) src) with
          | Ok a, Ok b -> a <> b
          | Error a, Error b ->
              not (String.equal (F.Error.to_string a) (F.Error.to_string b))
          | _ -> true)
        (List.init 16 (fun i -> i + 2))
    in
    check
      (Printf.sprintf "window straddle: %s is the same through every window 2..17" name)
      (differs = [])
  in
  same "the kitchen sink" kitchen_sink;
  same "a long identifier and a long literal"
    "var 0..1234567890123: a_rather_long_identifier_name_here :: output_var;\n\
     constraint int_le(a_rather_long_identifier_name_here, 1234567890123);\n\
     solve satisfy;\n";
  same "a string with escapes in an annotation"
    "var 0..1: x :: foo(\"a\\\"b\\nc\\td\\\\e\") :: output_var;\nsolve satisfy;\n";
  same "a float literal (lexical error, positioned)"
    "var 0..1: x;\nint: p = 1234.5;\nsolve satisfy;\n";
  same "an exponent (lexical error, positioned)"
    "var 0..1: x;\nint: p = 12e3;\nsolve satisfy;\n";
  same "a dot that is not a range (lexical error after `..`)"
    "var 0..1: x;\nint: p = 12.;\nsolve satisfy;\n";
  same "an unterminated string" "var 0..1: x :: foo(\"abc);\nsolve satisfy;\n";
  same "an unterminated block comment" "var 0..1: x;\n/* abc\n\n def\nsolve satisfy;\n";
  same "a block comment with a lone star"
    "var 0..1: x; /* a * b ** c */\nsolve satisfy;\n";
  same "an unexpected character"
    "var 0..1: x;\nconstraint int_le(x, 1) # 3;\nsolve satisfy;\n";
  same "a literal that does not fit"
    "var 0..1: x;\nint: p = 99999999999999999999999;\nsolve satisfy;\n";
  same "a colon that is not an annotation" "var 0..1:x::output_var;solve satisfy;\n";
  same "a missing solve item (error at the end of the file)"
    "var 0..1: x;\n%% trailing comment";
  same "two solve items (error at the second)"
    "var 0..1: x;\nsolve satisfy;\nsolve satisfy;\n";
  same "a truncated file (end inside an item)" "var 0..1: x;\nconstraint int_le(x,"

(* M16-file-review-T5 (D-0193): an integer literal is folded into its value where its
   digits lie, and [int_of_string_opt] is kept for one that straddles the window or does
   not fit. Every literal below, through every window from 2 to 17 and the default, must
   come out as [int_of_string_opt] reads its text: max_int, max_int + 1 (refused, quoted
   whole), leading zeros and short ones. *)
let test_int_literals () =
  let lits =
    [
      "0";
      "7";
      "0000000000000000000000000017";
      "4611686018427387903";
      "1234567890123";
      "99";
      "100";
      "4611686018427387900";
    ]
  in
  let expected = List.map int_of_string lits in
  List.iteri
    (fun k (text, v) ->
      let src1 =
        Printf.sprintf "var 0..1: x;\nconstraint int_le(x, %s);\nsolve satisfy;\n" text
      in
      List.iter
        (fun window ->
          match
            F.Error.catch (fun () -> F.Builder.of_string ~file:"<i>" ?window src1)
          with
          | Ok m ->
              check
                (Printf.sprintf "int literal %d (%s) is %d through window %s" k text v
                   (match window with None -> "default" | Some w -> string_of_int w))
                (List.map (fun c -> c.M.k) m.M.constraints
                = [ M.Int_le (M.Var 0, M.Const v) ])
          | Error _ -> check (Printf.sprintf "int literal %d (%s) parses" k text) false)
        (None :: List.init 16 (fun i -> Some (i + 2))))
    (List.combine lits expected);
  List.iter
    (fun window ->
      match
        F.Error.catch (fun () ->
            F.Builder.of_string ~file:"<i>" ?window
              "var 0..1: x;\n\
               constraint int_le(x, 004611686018427387904);\n\
               solve satisfy;\n")
      with
      | Ok _ -> check "int literal max_int + 1 is refused" false
      | Error e ->
          check_str
            (Printf.sprintf
               "int literal max_int + 1 is refused, quoted whole, through window %s"
               (match window with None -> "default" | Some w -> string_of_int w))
            ~expected:
              "<i>:2:22: error: integer literal `004611686018427387904` does not fit in \
               an OCaml int"
            ~actual:(F.Error.to_string e))
    (None :: List.init 16 (fun i -> Some (i + 2)))

(* M16-file-review-T5 (D-0193): the builder's variables by index are an array grown by
   doubling from 1024. Past the first growth, a variable is still found by its index (an
   error naming it), and an undomained one inferred after the growth gets its domain. *)
let test_many_variables () =
  let n = 3000 in
  let decls =
    String.concat "" (List.init n (fun i -> Printf.sprintf "var 0..1: v%d;\n" i))
  in
  let src =
    decls
    ^ "var int: y;\n\
       array [1..2] of int: a = [1, 2];\n\
       constraint int_lin_eq([1, -1], [y, v2999], 0);\n\
       solve satisfy;\n"
  in
  (match F.Error.catch (fun () -> F.Builder.of_string ~file:"<n>" src) with
  | Ok m ->
      check "many variables: 3001 in declaration order"
        (Array.length m.M.vars = n + 1
        && String.equal m.M.vars.(2047).M.v_name "v2047"
        && String.equal m.M.vars.(n).M.v_name "y");
      check "many variables: y inferred after the array grew"
        (m.M.vars.(n).M.v_dom = M.Drange (0, 1))
  | Error e ->
      check_str "many variables: builds" ~expected:"" ~actual:(F.Error.to_string e));
  let bad =
    decls
    ^ "array [1..2] of int: a = [1, 2];\n\
       constraint int_le(a[v2500], 1);\n\
       solve satisfy;\n"
  in
  match F.Error.catch (fun () -> F.Builder.of_string ~file:"<n>" bad) with
  | Ok _ -> check "many variables: a variable index is refused" false
  | Error e ->
      check "many variables: the refusal names v2500"
        (contains ~needle:"variable `v2500` was given" (F.Error.to_string e))

let test_misc_accepts () =
  let ok name src =
    match F.Error.catch (fun () -> F.Builder.of_string ~file:"<t>" src) with
    | Ok _ -> Printf.printf "ok   %s\n" name
    | Error e ->
        incr failures;
        Printf.printf "FAIL %s: %s\n" name (F.Error.to_string e)
  in
  ok "accept: maximize" "var 0..3: x;\nsolve maximize x;\n";
  ok "accept: seq_search"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     solve :: seq_search([int_search([x], input_order, indomain_max, complete), \
     int_search([y], first_fail, indomain_min, complete)]) satisfy;\n";
  ok "accept: constant folded out of a linear constraint"
    "var 0..3: x;\nconstraint int_lin_le([1, 1], [x, 2], 5);\nsolve satisfy;\n";
  ok "accept: unknown non-search annotations are ignored"
    "var 0..3: x :: var_is_introduced :: is_defined_var;\nsolve satisfy;\n";
  ok "accept: aliased variable" "var 0..3: x;\nvar 0..3: y = x;\nsolve satisfy;\n";
  ok "accept: array[int] parameter with access"
    "array [int] of int: a = [4, 5, 6];\n\
     var 0..9: x;\n\
     constraint int_le(x, a[3]);\n\
     solve satisfy;\n"

let test_constant_folding () =
  match
    F.Error.catch (fun () ->
        F.Builder.of_string ~file:"<t>"
          "var 0..3: x;\nconstraint int_lin_le([1, 1], [x, 2], 5);\nsolve satisfy;\n")
  with
  | Error e ->
      incr failures;
      Printf.printf "FAIL fold: %s\n" (F.Error.to_string e)
  | Ok m ->
      check "fold: constant moved to the right-hand side"
        (kinds m = [ M.Int_lin_le ([ (1, 0) ], 3) ])

(* ========================================================================= rejections *)

let test_rejections () =
  (* SPEC 2.1, normative: no defaulting to a machine-word range. M7-T19 (D-0083) gave an
     undomained `var int` bounds INFERENCE first; one that nothing bounds is still
     refused, and the message now says inference was tried. These two models have no
     constraint at all, so the refusal is exactly as unconditional as it was. *)
  reject "reject: var int with no domain" ~line:1 ~src:"var int: x;\nsolve satisfy;\n"
    ~needles:
      [
        "error";
        "`x`";
        "no domain";
        "bounds inference";
        "could not bound it";
        "finite domain";
        "machine-word range";
        "<test>:1:1";
      ];
  reject "reject: var int with no domain inside an array" ~line:1
    ~src:"array [1..2] of var int: xs;\nsolve satisfy;\n"
    ~needles:[ "`xs[1]`"; "no domain"; "could not bound it" ];
  (* SPEC 2.1, normative: name the builtin, never skip it. *)
  reject "reject: unknown builtin" ~line:2
    ~src:"var 1..3: x;\nconstraint frobnicate(x, 1);\nsolve satisfy;\n"
    ~needles:[ "unknown builtin"; "`frobnicate`"; "int_lin_le" ];
  (* M4-T1: `all_different_int` was this lane's example until its propagator landed,
     which is builder.ml's own rule working -- a builtin moves from [planned] to
     [implemented] in the same commit as its propagator, and its lane moves with it.
     What `all_different_int` owes the front end now is arity.

     M4-T3 took the LAST entry out of [planned], so there is no longer a builtin in
     SPEC 2.1 that the front end refuses as "not yet" and no lane can assert that
     wording. [unsupported_builtin]'s [Some] arm is therefore unreachable from any model
     -- deliberately kept, because the next row to widen the subset needs it -- and the
     "unknown builtin" lane above is what still exercises the function. *)
  reject "reject: all_different_int with the wrong arity" ~line:3
    ~src:
      "var 1..3: x;\n\
       var 1..3: y;\n\
       constraint all_different_int([x, y], 2);\n\
       solve satisfy;\n"
    ~needles:[ "`all_different_int`"; "expects 1 argument" ];
  (* `int_eq_reif` was this file's "builtin from a later milestone" lane until M3-T2
     implemented it. lib/flatzinc/builder.ml's header sets the rule -- a builtin moves
     from [planned] to [implemented] in the same commit as its propagator -- and this
     lane moves with it, from "not yet" to arity, which is what the front end still
     owes a reified builtin. The "later milestone" wording is now covered by the
     `array_int_element` lane below; [test_compile.ml]'s [test_reified] is where the
     four M3 builtins are checked to compile. *)
  reject "reject: a reified builtin with the wrong arity" ~line:3
    ~src:"var 1..3: x;\nvar bool: b;\nconstraint int_eq_reif(x, 2);\nsolve satisfy;\n"
    ~needles:[ "`int_eq_reif`"; "expects 3 argument" ];
  (* M4-T4b. `int_abs`, `int_times` and `int_div` moved from [planned] to
     [implemented], so what the front end still owes them is arity -- the same move
     the `int_eq_reif` lane above records for M3. `array_int_element` is still the
     "later milestone" case and its own lane below covers the wording. *)
  reject "reject: int_times with the wrong arity" ~line:2
    ~src:"var 1..3: x;\nconstraint int_times(x, 2);\nsolve satisfy;\n"
    ~needles:[ "`int_times`"; "expects 3 argument" ];
  reject "reject: int_abs with the wrong arity" ~line:2
    ~src:"var 1..3: x;\nconstraint int_abs(x);\nsolve satisfy;\n"
    ~needles:[ "`int_abs`"; "expects 2 argument" ];
  (* M4-T3. This lane was `array_int_element`'s "later milestone" case until its
     propagator landed; it moves to arity like every other one before it. The second
     lane is the one that is NOT just arity: SPEC 2.1 admits only a CONSTANT array, and
     lib/flatzinc/builder.ml refuses a variable element through [as_const] -- here,
     where the message can carry a source position and name the builtin, rather than
     several layers down in compile.ml. *)
  reject "reject: array_int_element with the wrong arity" ~line:2
    ~src:"var 1..3: x;\nconstraint array_int_element(x, [1, 2, 3]);\nsolve satisfy;\n"
    ~needles:[ "`array_int_element`"; "expects 3 argument" ];
  reject "reject: array_int_element over a VARIABLE array" ~line:3
    ~src:
      "var 1..3: x;\n\
       var 1..3: y;\n\
       constraint array_int_element(x, [1, y, 3], x);\n\
       solve satisfy;\n"
    ~needles:[ "`array_int_element`"; "every element of the array"; "constant" ];
  reject "reject: missing semicolon" ~line:2 ~src:"var 1..3: x\nsolve satisfy;\n"
    ~needles:[ "expected"; "`;`" ];
  reject "reject: unexpected character" ~line:1 ~src:"var 1..3: x @ y;\nsolve satisfy;\n"
    ~needles:[ "unexpected character" ];
  reject "reject: missing solve item" ~line:2 ~src:"var 1..3: x;\n"
    ~needles:[ "no `solve` item" ];
  reject "reject: undeclared identifier" ~line:2
    ~src:"var 1..3: x;\nconstraint int_le(z, 1);\nsolve satisfy;\n"
    ~needles:[ "undeclared identifier"; "`z`" ];
  reject "reject: wrong arity" ~line:2
    ~src:"var 1..3: x;\nconstraint int_le(x, 1, 2);\nsolve satisfy;\n"
    ~needles:[ "`int_le`"; "expects 2 argument" ];
  reject "reject: mismatched linear arrays" ~line:3
    ~src:
      "var 1..3: x;\n\
       var 1..3: y;\n\
       constraint int_lin_le([1, 2, 3], [x, y], 4);\n\
       solve satisfy;\n"
    ~needles:[ "coefficient array"; "3"; "2" ];
  reject "reject: variable coefficient" ~line:3
    ~src:
      "var 1..3: x;\n\
       var 1..3: y;\n\
       constraint int_lin_le([x, 1], [x, y], 4);\n\
       solve satisfy;\n"
    ~needles:[ "coefficient"; "must be a constant" ];
  reject "reject: float literal" ~line:2
    ~src:"var 1..3: x;\nconstraint int_le(x, 1.5);\nsolve satisfy;\n"
    ~needles:[ "floating-point" ];
  reject "reject: set of int" ~line:1 ~src:"set of int: s = {1};\nsolve satisfy;\n"
    ~needles:[ "`set of int` is not supported" ];
  reject "reject: duplicate declaration" ~line:2
    ~src:"var 1..3: x;\nvar 1..3: x;\nsolve satisfy;\n"
    ~needles:[ "declared more than once" ];
  reject "reject: empty domain" ~line:1 ~src:"var 3..1: x;\nsolve satisfy;\n"
    ~needles:[ "empty domain" ];
  (* M7-T9 shipped `smallest`, M7-T19 `anti_first_fail`; the example moved to
     `occurrence`, which is still unsupported. Same assertion, same strength -- see
     test_search_strategies below. *)
  reject "reject: unsupported search strategy" ~line:2
    ~src:
      "var 1..3: x;\n\
       solve :: int_search([x], occurrence, indomain_random, complete) satisfy;\n"
    ~needles:[ "unsupported variable-selection strategy"; "input_order" ];
  reject "reject: array initialiser length mismatch" ~line:1
    ~src:"array [1..3] of int: w = [1, 2];\nsolve satisfy;\n"
    ~needles:[ "`w`"; "initialiser" ];
  reject "reject: array index out of bounds" ~line:3
    ~src:
      "array [1..2] of int: w = [1, 2];\n\
       var 0..9: x;\n\
       constraint int_le(x, w[5]);\n\
       solve satisfy;\n"
    ~needles:[ "out of bounds"; "`w`" ];
  reject "reject: two solve items" ~line:3
    ~src:"var 1..3: x;\nsolve satisfy;\nsolve satisfy;\n"
    ~needles:[ "only one `solve` item" ]

(* ==================================================== the width cap (M1-T54, D-0028)

   Why these live in test_flatzinc.exe rather than test_compile.exe or test_proof.exe:
   the cap is two halves in two libraries -- the constant and the raise in
   [Baguette_proof.Encoding], the positioned diagnostic in [Baguette_flatzinc.Compile]
   -- and the thing worth testing is that they agree. This binary links both libraries,
   and the file-ownership protocol in CLAUDE.md put this file, not the other two, in the
   hands of the session that wrote the cap. If the cap ever moves, so should these.

   What is NOT here, deliberately. There is no model file in test/models/ for either
   side of the boundary. The reject side cannot be one: scripts/run_model_tests.sh
   requires exit 0, empty stderr and a matching .out, and a refused model is exit 3 with
   a diagnostic. The accept side must not be one: a model declared at the cap would
   emit a 1.3 MB .opb, which is the artefact the cap exists to prevent, and "no test may
   declare a wide domain" is a house rule with three memory-ceiling incidents behind it.
   The accept side of the pair below therefore stops at compilation: nothing solves, and
   nothing writes a proof. The "under the cap it still solves and the proof still
   verifies" half is carried by test/models/width_root_unsat.fzn at w = 999, which is
   deliberate and measured, runs in the model suite with veripb over its proof, and is
   a factor of ten below the cap. *)

module E = Baguette_proof.Encoding

let cap = E.For_tests.max_order_width

(* A Compile-level rejection: [src] parses, and then [Compile.compile] must refuse it,
   naming every needle and reporting a position on [line]. Distinct from [reject]
   above, which only runs the builder. *)
let reject_compile name ~src ~line ~needles =
  let built = F.Error.catch (fun () -> F.Builder.of_string ~file:"<test>" src) in
  match built with
  | Error (e : F.Error.t) ->
      incr failures;
      Printf.printf "FAIL %s: the model did not even parse: %s\n" name
        (F.Error.to_string e)
  | Ok m -> (
      match F.Error.catch (fun () -> F.Compile.compile m) with
      | Ok _ ->
          incr failures;
          Printf.printf "FAIL %s: expected a rejection, compile accepted the model\n" name
      | Error (e : F.Error.t) ->
          let msg = F.Error.to_string e in
          let missing = List.filter (fun s -> not (contains ~needle:s msg)) needles in
          if missing <> [] then (
            incr failures;
            Printf.printf "FAIL %s: message does not mention %s\n       message: %s\n"
              name
              (String.concat ", " (List.map (Printf.sprintf "%S") missing))
              msg)
          else if e.F.Error.pos.F.Pos.line <> line then (
            incr failures;
            Printf.printf
              "FAIL %s: expected the error on line %d, got line %d\n       message: %s\n"
              name line e.F.Error.pos.F.Pos.line msg)
          else if e.F.Error.pos.F.Pos.col <= 0 then (
            incr failures;
            Printf.printf "FAIL %s: error carries no column\n       message: %s\n" name
              msg)
          else Printf.printf "ok   %s (%s)\n" name (F.Pos.to_string e.F.Error.pos))

let accepts_compile name ~src =
  let built = F.Error.catch (fun () -> F.Builder.of_string ~file:"<test>" src) in
  match built with
  | Error (e : F.Error.t) ->
      incr failures;
      Printf.printf "FAIL %s: the model did not parse: %s\n" name (F.Error.to_string e)
  | Ok m -> (
      match F.Error.catch (fun () -> F.Compile.compile m) with
      | Ok _ -> Printf.printf "ok   %s\n" name
      | Error (e : F.Error.t) ->
          incr failures;
          Printf.printf "FAIL %s: compile refused a model it should accept: %s\n" name
            (F.Error.to_string e))

let raises_width_too_large f =
  match f () with
  | _ -> `Accepted
  | exception E.Width_too_large (x, lo, hi) -> `Refused (x, lo, hi)
  | exception e -> `Other (Printexc.to_string e)

(* [order_width_exceeds] is a pure predicate over a pair of bounds: it declares no
   variable, builds no ladder and allocates nothing whatever the pair is. The
   declared-width lint (scripts/check_test_widths.py) matches on the ~lo:/~hi: labels
   wherever they appear and cannot tell a predicate from a declaration, so every call
   below goes through this positional wrapper. That keeps the lint aimed at the two
   real declarations in this file rather than at thirteen predicate calls -- the point
   of a lint nobody has learned to wave through. *)
let width_over lo hi = E.order_width_exceeds (E.For_tests.default ()) ~lo ~hi

(* ------------------------------------------------------------------ M7-T1
   The cap became an OPTION, so this block became a pair: an INVERSION and a CONTROL.

   Until M7-T1 the width cap was a refusal in the default build, and everything below
   asserted it. The refusal came from the 15 GB laptop baguette was written on, the
   corpus now runs on a 2 TB node, and D-0028's real cost -- proof size and checker
   time -- is not repealed by either machine. So [max_order_width] stops being a
   THRESHOLD and becomes a SUGGESTED LIMIT: the same 10 000, reachable on request.

   Both halves are kept, deliberately:

     INVERSION  with the default (no limit) the declaration that used to be refused is
                now ACCEPTED, and builds its whole ladder. This is the change.
     CONTROL    with [order_width_limit := Some cap] every assertion the old build made
                still holds, unchanged, word for word. This is what proves the option
                RESTORES the old behaviour rather than approximating it.

   Deleting either half would leave a reader unable to tell which one moved. *)

let with_width_limit lim f =
  let saved = (E.For_tests.default ()).E.order_width_limit in
  E.For_tests.update_default (fun c -> { c with E.order_width_limit = lim });
  Fun.protect
    ~finally:(fun () ->
      E.For_tests.update_default (fun c -> { c with E.order_width_limit = saved }))
    f

(* The only two [declare_int] calls in this file, and the only two lines in the tree
   that ask for a wide ladder on purpose. Both are marked for the width lint, because
   the width is not incidental here: it IS the subject. Measured cost of the pair, with
   /usr/bin/time -v over the whole binary: 13 MB peak RSS, 0.05 s wall. The accepted one
   builds [cap - 1] = 9 999 clause records in memory; nothing writes an .opb, nothing
   propagates and nothing emits a proof, which is the line this file does not cross --
   a model at the cap emits a 407 kB .opb, and that artefact is what the cap exists to
   keep out of the suite. *)
let ladder_at_cap () =
  let e = E.create () in
  E.declare_int e "x" ~lo:0 ~hi:cap (* width-ok: M1-T54, the cap is the subject *);
  (e, E.For_tests.n_constraints e)

let declare_one_over e =
  E.declare_int e "wide" ~lo:0 ~hi:(cap + 1) (* width-ok: M1-T54 refusal *);
  (* Reached only if the cap wrongly accepted, which [raises_width_too_large] reports
     as `Accepted`. The clause count is returned so that failure says how far the
     ladder got before anyone noticed. *)
  E.For_tests.n_constraints e

(* ------------------------------------------------------------ the INVERSION *)
(* The default build. No limit is set, and the declaration that M1-T54 refused is
   encoded. The clause count is the half that matters: it shows the ladder was really
   built, rather than the refusal having been replaced by some quieter decline. *)
let test_width_cap_default () =
  with_width_limit None (fun () ->
      check "M7-T1: the default build sets no width limit"
        ((E.For_tests.default ()).E.order_width_limit = None);
      check_str "M7-T1: and says so" ~expected:"unlimited"
        ~actual:(E.order_width_limit_string (E.For_tests.default ()));
      (match raises_width_too_large (fun () -> declare_one_over (E.create ())) with
      | `Accepted ->
          Printf.printf
            "ok   M7-T1: width %d, one over the OLD cap, is now encoded not refused\n"
            (cap + 1)
      | `Refused (x, lo, hi) ->
          incr failures;
          Printf.printf
            "FAIL M7-T1: the default build still refuses %s over %d..%d on width\n" x lo
            hi
      | `Other s ->
          incr failures;
          Printf.printf "FAIL M7-T1: declaring one over the old cap raised %s\n" s);
      let over = declare_one_over (E.create ()) in
      check_str "M7-T1: and builds its whole ladder" ~expected:(string_of_int cap)
        ~actual:(string_of_int over);
      (* The predicate agrees with the door. *)
      check "M7-T1: order_width_exceeds is false one over the old cap"
        (not (width_over 0 (cap + 1)));
      check "M7-T1: and false for a width the old cap refused by three orders"
        (not (width_over 0 10_000_000));
      (* THE ONE REFUSAL THAT IS NOT AN OPTION. A width that is not representable as a
         native int has no ladder to build and no count to report; [declare_int] would
         sit in a 2^64 loop. That is an ARITHMETIC refusal, in the family of
         [Unrepresentable], and no flag turns it off. A future session reading "M7-T1
         removed the width limits" will try to remove this one too. *)
      check "M7-T1: min_int..max_int is STILL refused with no limit set -- the width is"
        (width_over min_int max_int);
      check "M7-T1: not representable, which is arithmetic, not a budget"
        (width_over min_int (min_int + cap + 1) = false);
      match
        raises_width_too_large (fun () ->
            let e = E.create () in
            (* An unrepresentable width IS the subject here, and it allocates
               nothing: declare_int refuses before the ladder. The marker below is
               for scripts/check_test_widths.py, which reads one line at a time. *)
            E.declare_int e "huge" ~lo:min_int ~hi:max_int (* width-ok: M7-T1 *);
            E.For_tests.n_constraints e)
      with
      | `Refused ("huge", _, _) ->
          Printf.printf
            "ok   M7-T1: declare_int refuses an unrepresentable width with no limit set\n"
      | `Refused (x, _, _) ->
          incr failures;
          Printf.printf "FAIL M7-T1: refused, but named %s\n" x
      | `Accepted ->
          incr failures;
          Printf.printf "FAIL M7-T1: declare_int ACCEPTED min_int..max_int\n"
      | `Other s ->
          incr failures;
          Printf.printf "FAIL M7-T1: min_int..max_int raised %s, not Width_too_large\n" s)

(* M7-T1: the warning that replaced the refusal. The default build must not be silent
   about an expensive encoding -- a silent success is as wrong as a silent failure -- so
   this captures the sink and asserts the text a reader actually sees. *)
let test_width_warning () =
  with_width_limit None (fun () ->
      let buf = Buffer.create 512 in
      let saved_sink = !E.warn_sink in
      let saved_warn = (E.For_tests.default ()).E.width_warn_threshold in
      E.For_tests.set_warn_sink (Buffer.add_string buf);
      E.For_tests.update_default (fun c -> { c with E.width_warn_threshold = Some cap });
      (let e = E.create () in
       E.declare_int e "wide" ~lo:0 ~hi:(cap + 1) (* width-ok: M7-T1, the subject *));
      let msg = Buffer.contents buf in
      E.For_tests.set_warn_sink saved_sink;
      E.For_tests.update_default (fun c -> { c with E.width_warn_threshold = saved_warn });
      check "M7-T1: an over-wide declaration warns" (msg <> "");
      List.iter
        (fun needle ->
          check
            (Printf.sprintf "M7-T1: the warning says %S" needle)
            (contains ~needle msg))
        [
          "warning";
          "`wide`";
          Printf.sprintf "a width of %d" (cap + 1);
          "one Boolean per value";
          "Baguette will encode it";
          "too large to store";
          "--max-order-width";
          "--width-warn=none";
        ];
      (* Silenceable, and silencing it is the only thing that changes. *)
      let buf2 = Buffer.create 16 in
      E.For_tests.set_warn_sink (Buffer.add_string buf2);
      E.For_tests.update_default (fun c -> { c with E.width_warn_threshold = None });
      (let e = E.create () in
       E.declare_int e "wide" ~lo:0 ~hi:(cap + 1) (* width-ok: M7-T1, the subject *));
      E.For_tests.set_warn_sink saved_sink;
      E.For_tests.update_default (fun c -> { c with E.width_warn_threshold = saved_warn });
      check "M7-T1: --width-warn=none silences it" (Buffer.contents buf2 = "");
      (* And under the threshold nothing is said at all. *)
      let buf3 = Buffer.create 16 in
      E.For_tests.set_warn_sink (Buffer.add_string buf3);
      (let e = E.create () in
       E.declare_int e "narrow" ~lo:0 ~hi:9);
      E.For_tests.set_warn_sink saved_sink;
      check "M7-T1: a narrow declaration says nothing" (Buffer.contents buf3 = ""))

(* -------------------------------------------------------------- the CONTROL *)
(* Every assertion the pre-M7 build made, unchanged, under an explicit limit. If this
   passes, --max-order-width=10000 is the old build and not an approximation of it. *)
let test_width_cap_boundary () =
  (* ------------------------------------------------------------------ the constant *)
  (* width_root_unsat.fzn is at w = 999 and is load-bearing: a cap that refuses it
     breaks the model suite. Assert the headroom rather than trusting it. *)
  check "width cap: leaves room for width_root_unsat's w = 999" (cap >= 999);
  check "width cap: at least a factor of 10 above w = 999" (cap >= 9990);
  check_str "width cap: the constant is 10 000" ~expected:"10000"
    ~actual:(string_of_int cap);

  (* ----------------------------------------- the boundary, at Encoding's own door *)
  (* Exactly at the cap: accepted, and the ladder is the full [cap - 1] clauses. The
     clause count is the half that matters -- it shows the declaration really built the
     encoding, rather than being declined by something upstream of the ladder. *)
  (match raises_width_too_large ladder_at_cap with
  | `Accepted -> ()
  | `Refused _ ->
      incr failures;
      Printf.printf "FAIL width cap: Encoding refused width %d, which is AT the cap\n" cap
  | `Other s ->
      incr failures;
      Printf.printf "FAIL width cap: declaring at the cap raised %s\n" s);
  let _, at_cap = ladder_at_cap () in
  check_str "width cap: a domain AT the cap builds its whole ladder"
    ~expected:(string_of_int (cap - 1))
    ~actual:(string_of_int at_cap);

  (* One unit over: refused, and refused by name. *)
  (match raises_width_too_large (fun () -> declare_one_over (E.create ())) with
  | `Refused ("wide", 0, hi) when hi = cap + 1 ->
      Printf.printf "ok   width cap: width %d is refused by Encoding.declare_int\n"
        (cap + 1)
  | `Refused (x, lo, hi) ->
      incr failures;
      Printf.printf "FAIL width cap: refused, but reported %s over %d..%d\n" x lo hi
  | `Accepted ->
      incr failures;
      Printf.printf "FAIL width cap: Encoding ACCEPTED width %d, one over the cap\n"
        (cap + 1)
  | `Other s ->
      incr failures;
      Printf.printf "FAIL width cap: width %d raised %s, not Width_too_large\n" (cap + 1)
        s);

  (* A refused declaration must leave no trace: the variable is not declared, and no
     constraint id was minted. Otherwise a caller that catches the exception carries on
     against a half-built encoding, and the ids in the .opb no longer match the proof
     (I-X5). *)
  let e_trace = E.create () in
  (try ignore (declare_one_over e_trace) with E.Width_too_large _ -> ());
  check "width cap: a refused declaration declares nothing"
    (not (E.is_declared e_trace "wide"));
  check_str "width cap: a refused declaration mints no constraint id" ~expected:"0"
    ~actual:(string_of_int (E.For_tests.n_constraints e_trace));

  (* The mixed-sign branch of [order_width_exceeds], where hi - lo is the width but
     neither bound is. -5000..5000 is exactly the cap; one more either way is not. *)
  check "width cap: -5000..5000 (width 10 000) is inside the cap"
    (not (width_over (-5000) 5000));
  check "width cap: -5001..5000 (width 10 001) is outside it" (width_over (-5001) 5000);
  check "width cap: -5000..5001 (width 10 001) is outside it" (width_over (-5000) 5001);
  (* A width that is not itself representable. min_int..max_int has width 2^64 - 1, and
     a cap that computed [hi - lo] would get -1 here and accept it -- which is the
     failure mode this codebase keeps finding: a check that cannot see its own subject
     fail. Also the genuinely degenerate widths, which must stay accepted. *)
  check "width cap: min_int..max_int is refused, not wrapped to width -1"
    (width_over min_int max_int);
  check "width cap: min_int..(min_int + cap) is inside the cap"
    (not (width_over min_int (min_int + cap)));
  check "width cap: min_int..(min_int + cap + 1) is outside it"
    (width_over min_int (min_int + cap + 1));
  check "width cap: max_int..max_int (width 0) is inside the cap"
    (not (width_over max_int max_int));
  check "width cap: min_int..min_int (width 0) is inside the cap"
    (not (width_over min_int min_int));
  check "width cap: 0..0 is inside the cap" (not (width_over 0 0));
  check "width cap: a bool's 0..1 is inside the cap" (not (width_over 0 1));

  (* ------------------------------------- the boundary, on the path a user goes down *)
  (* The same pair through Compile, which is where the diagnostic comes from. AT the
     cap is accepted: it compiles, and nothing here solves it or writes its proof.
     ONE OVER is refused, with a position and with the numbers in the message.

     Both bounds are far below Checked.limit = max_int / 16, so the arithmetic cap
     (M1-T23) cannot be what fires -- and the needles below check the message is the
     width one, not the overflow one. A single over-the-cap rejection proves nothing on
     its own: the pair, and the wording, are what locate the boundary. *)
  (* M4-T4b: each of the three, in the shape whose auxiliaries differ -- a case
     variable, a constant case variable, and a sign that the declaration settles. *)
  accepts_compile "arith: int_times over two variables"
    ~src:
      "var -2..2: x;\n\
       var -2..2: y;\n\
       var -4..4: z;\n\
       constraint int_times(x, y, z);\n\
       solve satisfy;\n";
  accepts_compile "arith: int_times with a constant factor (the linear path)"
    ~src:"var -2..2: x;\nvar -6..6: z;\nconstraint int_times(x, 3, z);\nsolve satisfy;\n";
  accepts_compile "arith: int_div with a constant divisor"
    ~src:"var -5..5: x;\nvar -5..5: q;\nconstraint int_div(x, 2, q);\nsolve satisfy;\n";
  accepts_compile "arith: int_div with a divisor whose domain contains zero"
    ~src:
      "var -5..5: x;\n\
       var -2..2: y;\n\
       var -5..5: q;\n\
       constraint int_div(x, y, q);\n\
       solve satisfy;\n";
  accepts_compile "arith: int_abs with the sign settled by the declaration"
    ~src:"var 1..5: x;\nvar 0..5: z;\nconstraint int_abs(x, z);\nsolve satisfy;\n";
  accepts_compile "arith: int_abs over a constant"
    ~src:"var 0..9: z;\nconstraint int_abs(-4, z);\nsolve satisfy;\n";
  ()

(* M22-review-T3: the unit test for M22-review-T1 (docs/reports/2026-11-23-code-review.md
   section 1.1). [Builder]'s [lin_terms] moves a constant operand of [int_lin_*] to the
   right-hand side; it did so with an unchecked [r - coeff * n], so 2^61 * 4 wrapped to 0,
   the row became `x <= 0`, and the run printed `x = 0` with a proof veripb verified. The
   fold now goes through [Checked]. Three cases: the overflow the report found, refused by
   the builder with the limit named; a fold that does not overflow but leaves the
   right-hand side above [Checked.limit], refused by compile.ml's cap; and two large
   products that cancel exactly, accepted with the right row. The constants are large, the
   declared domains are not. *)
let test_m22t3_constant_fold () =
  let limit = Baguette_core.Checked.limit in
  (* 2^61 * 4 = 2^63 is one past max_int's range: the fold overflows. *)
  reject "M22-T3: a constant operand whose product overflows is refused by the builder"
    ~line:2
    ~src:
      "var 0..1: x :: output_var;\n\
       constraint int_lin_le([2305843009213693952, 1], [4, x], 0);\n\
       solve satisfy;\n"
    ~needles:
      [
        "int_lin_le";
        "2305843009213693952";
        "arithmetic limit";
        string_of_int limit;
        "Rescale the coefficients";
      ];
  (* 2^59 * 1 folds to a right-hand side of -2^59 without overflowing, so the builder
     accepts it; |rhs| = 2^59 > Checked.limit = max_int / 16, so compile's cap refuses. *)
  reject_compile
    "M22-T3: a fold that fits but leaves |rhs| above Checked.limit is refused by the cap"
    ~line:2
    ~src:
      "var 0..1: x :: output_var;\n\
       constraint int_lin_le([576460752303423488, 1], [1, x], 0);\n\
       solve satisfy;\n"
    ~needles:[ "arithmetic limit"; Printf.sprintf "the limit is %d" limit ];
  (* 2^60 * 2 - 2^60 * 2 = 0: each product is 2^61, inside the 63-bit range, and exact
     arithmetic cancels them, so the row is x <= 0 and the model is accepted. *)
  let cancel =
    "var 0..1: x :: output_var;\n\
     constraint int_lin_le([1152921504606846976, -1152921504606846976, 1], [2, 2, x], 0);\n\
     solve satisfy;\n"
  in
  accepts_compile "M22-T3: large constant products that cancel are accepted" ~src:cancel;
  match F.Error.catch (fun () -> F.Builder.of_string ~file:"<test>" cancel) with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M22-T3: the cancelling model was refused: %s\n"
        (F.Error.to_string e)
  | Ok m ->
      check "M22-T3: the cancelling products fold to the row x <= 0"
        (match List.map (fun (c : M.constr) -> c.M.k) m.M.constraints with
        | [ M.Int_lin_le ([ (1, _) ], 0) ] -> true
        | _ -> false)

(* M7-T1: the compile-level half of the CONTROL, lifted out of [test_rejections] so it
   can be run under an explicit limit. Every assertion is the pre-M7 one, unchanged. *)
let test_width_cap_compile () =
  accepts_compile "width cap: compile accepts a domain at the cap"
    ~src:(Printf.sprintf "var 0..%d: x :: output_var;\nsolve satisfy;\n" cap);
  reject_compile "width cap: compile refuses a domain one over the cap" ~line:1
    ~src:(Printf.sprintf "var 0..%d: x :: output_var;\nsolve satisfy;\n" (cap + 1))
    ~needles:
      [
        "error";
        "`x`";
        Printf.sprintf "0..%d" (cap + 1);
        Printf.sprintf "a width of %d" (cap + 1);
        Printf.sprintf "baguette's limit is %d" cap;
        (* M7-T1: the message now says the refusal is opt-in, and it is telling the
           truth -- this test had to ASK for the limit to see it at all. *)
        "M7-T1: this refusal is OFF by default";
        "order encoding";
        "legal FlatZinc";
        "Narrow the declared domain";
        "<test>:1:1";
      ];
  (* Negative and mixed-sign, through the front end too, so the branch that cannot
     subtract is exercised from the outside as well. *)
  accepts_compile "width cap: compile accepts -5000..5000"
    ~src:"var -5000..5000: x :: output_var;\nsolve satisfy;\n";
  reject_compile "width cap: compile refuses -5001..5000" ~line:1
    ~src:"var -5001..5000: x :: output_var;\nsolve satisfy;\n"
    ~needles:[ "`x`"; "-5001..5000"; "a width of 10001" ];
  (* The width is per variable, and the variable named must be the offending one --
     not the first in the model, and not the last. *)
  reject_compile "width cap: the diagnostic names the offending variable" ~line:3
    ~src:
      (Printf.sprintf
         "var 0..3: a :: output_var;\n\
          var 0..3: b :: output_var;\n\
          var 0..%d: wide :: output_var;\n\
          var 0..3: c :: output_var;\n\
          solve satisfy;\n"
         (cap + 1))
    ~needles:[ "`wide`"; "a width of " ^ string_of_int (cap + 1) ];
  (* A model over BOTH caps is told about the arithmetic one: narrowing to 10 000 would
     not have made it representable, so the width message would send the reader to fix
     the wrong thing. This pins the order of the two passes in Compile. *)
  reject_compile "width cap: over both caps reports the arithmetic cap first" ~line:1
    ~src:"var 0..1000000000000000000: x :: output_var;\nsolve satisfy;\n"
    ~needles:[ "`x`"; "arithmetic limit" ];
  (* And a model over the width cap only must NOT be told about arithmetic. The
     inverse of the case above, and the one that would silently hide a hole in the
     width pass if the arithmetic message ever widened to cover width. *)
  let width_only_msg =
    let m =
      F.Builder.of_string ~file:"<test>"
        (Printf.sprintf "var 0..%d: x;\nsolve satisfy;\n" (cap + 1))
    in
    match F.Error.catch (fun () -> F.Compile.compile m) with
    | Ok _ -> "ACCEPTED"
    | Error (e : F.Error.t) -> F.Error.to_string e
  in
  check "width cap: the width message does not mention the arithmetic limit"
    (not (contains ~needle:"arithmetic limit" width_only_msg))

(* M7-T1, the compile-level INVERSION: the .fzn that [reject_compile] refuses above,
   under the default build, compiles. Same source text, opposite verdict, and the only
   difference between them is the limit. *)
let test_width_cap_compile_default () =
  with_width_limit None (fun () ->
      accepts_compile "M7-T1: compile accepts the domain one over the old cap"
        ~src:(Printf.sprintf "var 0..%d: x :: output_var;\nsolve satisfy;\n" (cap + 1));
      accepts_compile "M7-T1: compile accepts -5001..5000"
        ~src:"var -5001..5000: x :: output_var;\nsolve satisfy;\n";
      (* The ARITHMETIC cap is untouched by M7-T1 and still refuses, first and with its
         own wording. A session removing "the width limits" must not take this with it. *)
      reject_compile "M7-T1: the arithmetic cap still refuses, default build" ~line:1
        ~src:"var 0..1000000000000000000: x :: output_var;\nsolve satisfy;\n"
        ~needles:[ "`x`"; "arithmetic limit" ])

(* =========================================== M7-T7: constants in a search array

   `int_search([x, 3, y], ...)` used to refuse the WHOLE MODEL. It does not any more: a
   constant in the array is a variable with nothing left to decide, so it is skipped and
   the annotation is honoured over the variables that remain (docs/SPEC.md 3.4).

   These assertions are on the DECISION, not on the answer, for the reason
   test_compile.ml states at length: a solver that dropped the annotation entirely and
   searched by [spec_order] would answer every one of these models correctly. The
   decision is the only thing that distinguishes honouring the annotation from ignoring
   it, so the decision is what is checked. *)

module Search = Baguette_core.Search
module Var = Baguette_core.Var

(* The order [Compile] built for [src], applied to [cands] (model variable indices).
   [None] means the model carries no usable annotation at all. *)
let decision_of ?cands src =
  let m = F.Builder.of_string ~file:"<t>" src in
  let c = F.Compile.compile m in
  match c.F.Compile.order with
  | None -> None
  | Some order ->
      let cands =
        match cands with
        | Some idxs -> Array.of_list (List.map Var.of_int idxs)
        | None -> Search.unfixed c.F.Compile.store
      in
      (* M7-T12: see test_compile.ml's [decision_of] -- the value choices asserted on
         here are all [Split]s and [as_split] is where that stops being an assumption.
         [choice_of] below is the one that does not assume it. *)
      Some (Search.as_split (order c.F.Compile.store cands))

(* M7-T12: the same, without the [Split] assumption. `indomain_median` is the only value
   choice that can return an [Assign], and the assertion this file owes for it is which
   of the two it returned -- so the [as_split] above would throw away exactly the thing
   under test. *)
let choice_of ?cands src =
  let m = F.Builder.of_string ~file:"<t>" src in
  let c = F.Compile.compile m in
  match c.F.Compile.order with
  | None -> None
  | Some order ->
      let cands =
        match cands with
        | Some idxs -> Array.of_list (List.map Var.of_int idxs)
        | None -> Search.unfixed c.F.Compile.store
      in
      Some (order c.F.Compile.store cands)

let test_search_constants () =
  (* (a) MIXED array. Three variables, declared wide/narrow/mid, and the annotation
     writes `[3, narrow, 7, wide]` -- two constants among two variables, with a constant
     FIRST so that a naive "skip only trailing constants" would still fail.

       wide    0..7   declared first
       narrow  0..1   declared second
       mid     0..5   declared third, NOT named by the annotation

     `input_order` must pick the first still-unfixed element OF THE ANNOTATION'S ARRAY.
     With the constants removed that array is [narrow; wide], so the decision must be on
     [narrow] (index 1) -- which is neither declaration order (that would be [wide],
     index 0) nor first-fail-over-everything. And [indomain_max] must split it at
     hi - 1 = 0, high side first. *)
  let mixed vsel valsel =
    Printf.sprintf
      "var 0..7: wide;\n\
       var 0..1: narrow;\n\
       var 0..5: mid;\n\
       constraint int_le(wide, 7);\n\
       constraint int_le(narrow, 1);\n\
       constraint int_le(mid, 5);\n\
       solve :: int_search([3, narrow, 7, wide], %s, %s, complete) satisfy;\n"
      vsel valsel
  in
  (match F.Error.catch (fun () -> decision_of (mixed "input_order" "indomain_max")) with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T7 (a): a mixed search array was refused: %s\n"
        (F.Error.to_string e)
  | Ok None ->
      incr failures;
      print_endline
        "FAIL M7-T7 (a): the mixed array left no annotation at all; the variables in it \
         must still be searched"
  | Ok (Some d) ->
      check "M7-T7 (a): input_order over [3, narrow, 7, wide] decides `narrow`"
        (Var.to_int d.Search.d_var = 1);
      check "M7-T7 (a): ... and indomain_max splits it high-first at hi - 1"
        (d.Search.d_split = 0 && d.Search.d_high_first));
  (* The same array under [first_fail] must pick [narrow] too -- but that is not evidence
     on its own, so the discriminating case is [wide] made narrowest of the two NAMED
     variables while [mid] (unnamed, narrower still) is a candidate. first_fail over the
     ANNOTATION'S subset must pick from {wide, narrow}, never [mid]. *)
  (match
     F.Error.catch (fun () ->
         decision_of ~cands:[ 0; 1; 2 ]
           "var 0..7: wide;\n\
            var 0..1: narrow;\n\
            var 0..5: mid;\n\
            constraint int_le(wide, 7);\n\
            constraint int_le(narrow, 1);\n\
            constraint int_le(mid, 5);\n\
            solve :: int_search([3, wide, 7], input_order, indomain_min, complete) \
            satisfy;\n")
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T7 (a2): refused: %s\n" (F.Error.to_string e)
  | Ok None ->
      incr failures;
      print_endline "FAIL M7-T7 (a2): the annotation was dropped entirely"
  | Ok (Some d) ->
      check
        "M7-T7 (a2): a single variable among constants is still the annotation's subset"
        (Var.to_int d.Search.d_var = 0
        && d.Search.d_split = 0 && not d.Search.d_high_first));
  (* (b) ALL-CONSTANT array. The phase is empty, which is legal: it contributes no
     decision, and `seq_search` falls through to the NEXT phase. Here the second phase
     names [mid], so the decision must be on [mid] (index 2) -- not on [wide] (index 0),
     which is what a fallback to [spec_order]'s declaration-order-ish pick would look
     like if the empty phase had swallowed the sequence. *)
  (match
     F.Error.catch (fun () ->
         decision_of ~cands:[ 0; 1; 2 ]
           "var 0..7: wide;\n\
            var 0..1: narrow;\n\
            var 0..5: mid;\n\
            constraint int_le(wide, 7);\n\
            constraint int_le(narrow, 1);\n\
            constraint int_le(mid, 5);\n\
            solve :: seq_search([int_search([1, 2, 3], input_order, indomain_min, \
            complete), int_search([mid], input_order, indomain_max, complete)]) satisfy;\n")
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T7 (b): an all-constant search array was refused: %s\n"
        (F.Error.to_string e)
  | Ok None ->
      incr failures;
      print_endline "FAIL M7-T7 (b): the whole seq_search was dropped"
  | Ok (Some d) ->
      check "M7-T7 (b): an all-constant phase makes no decision; seq_search falls through"
        (Var.to_int d.Search.d_var = 2);
      check "M7-T7 (b): ... and the phase that DID fire is the one that chose the value"
        (d.Search.d_split = 4 && d.Search.d_high_first));
  (* (b2) An all-constant array as the ONLY annotation: no phase can fire, so every
     decision comes from docs/SPEC.md 3.4's default. It must not raise and must not
     deadlock -- [Search.sequence]'s fallback is what carries it. *)
  (match
     F.Error.catch (fun () ->
         decision_of ~cands:[ 0; 1 ]
           "var 0..7: wide;\n\
            var 0..1: narrow;\n\
            constraint int_le(wide, 7);\n\
            constraint int_le(narrow, 1);\n\
            solve :: int_search([1, 2, 3], input_order, indomain_max, complete) satisfy;\n")
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T7 (b2): refused: %s\n" (F.Error.to_string e)
  | Ok None ->
      (* Legal too: no phase can ever fire, so "no annotation" and "one empty phase" are
         the same search. Either shape passes; a raise or a wrong decision does not. *)
      check "M7-T7 (b2): an only-constants annotation searches by the 3.4 default" true
  | Ok (Some d) ->
      (* [spec_order] = first_fail + indomain_min: [narrow] (index 1), low side first. *)
      check "M7-T7 (b2): an only-constants annotation searches by the 3.4 default"
        (Var.to_int d.Search.d_var = 1
        && d.Search.d_split = 0 && not d.Search.d_high_first));
  (* The strategy checks are NOT relaxed by an empty array: 3.4 says an unsupported
     strategy MUST be refused, and an array that happens to hold only constants does not
     change what the annotation asked for. *)
  (* M7-T9 shipped `smallest`, which this assertion used to use as its example of an
     unsupported strategy, and M7-T19 `anti_first_fail`, its next example. The assertion
     is unchanged in strength -- `dom_w_deg` is still unsupported and still must be
     refused; only the example moved. *)
  reject "M7-T7: an all-constant array does not excuse an unsupported strategy" ~line:2
    ~src:
      "var 1..3: x;\n\
       solve :: int_search([1, 2], dom_w_deg, indomain_min, complete) satisfy;\n"
    ~needles:[ "unsupported variable-selection strategy" ];
  reject "M7-T7: ... nor an unsupported value choice" ~line:2
    ~src:
      "var 1..3: x;\n\
       solve :: int_search([1, x], input_order, indomain_random, complete) satisfy;\n"
    ~needles:[ "unsupported value-choice strategy" ]

(* ====================================== M7-T9: smallest, largest, indomain_split

   Three of the four strategies docs/ROADMAP.md M7-T9 sized. The fourth,
   `indomain_median`, is REFUSED and its refusal is asserted below beside them --
   `lib/flatzinc/builder.ml` carries the argument, and the short version is that a
   baguette decision is one order literal, so assigning an interior value is not a
   value-choice change but a change to the decision shape.

   EVERY ASSERTION HERE IS ON THE DECISION, NOT ON THE ANSWER, and for these four that
   is not a stylistic preference: a value choice cannot change the answer at all (the
   search is complete either way), and a variable choice changes only the order the
   leaves are visited in. A test that checked the solution could not tell any of these
   apart from `input_order`, from each other, or from the annotation being dropped on
   the floor -- which is the failure docs/SPEC.md 3.4 exists to forbid. *)

(* The four-way model. FIVE variables, chosen so that the four variable-selection
   strategies pick FOUR DIFFERENT ONES, and so that the reading of `largest` this project
   did NOT take picks a fifth:

     index  name  domain  size  lo  hi
       0    w     4..8      5    4   8
       1    x     0..6      7    0   6
       2    y     2..3      2    2   3
       3    z     5..9      5    5   9
       4    u     7..8      2    7   8

   input_order -> w  (first in the annotation's array)
   first_fail  -> y  (smallest domain; ties with u at 2, broken by array order)
   smallest    -> x  (smallest domain MINIMUM, 0)
   largest     -> z  (largest domain MAXIMUM, 9)

   and the rejected reading of `largest` -- "the largest domain minimum" -- would pick
   u (lo = 7), which is why u is in the model. Without it `largest` and "largest lo"
   agree and the assertion would be evidence of nothing. *)
let quad vsel valsel =
  Printf.sprintf
    "var 4..8: w;\n\
     var 0..6: x;\n\
     var 2..3: y;\n\
     var 5..9: z;\n\
     var 7..8: u;\n\
     constraint int_le(w, 8);\n\
     constraint int_le(x, 6);\n\
     constraint int_le(y, 3);\n\
     constraint int_le(z, 9);\n\
     constraint int_le(u, 8);\n\
     solve :: int_search([w, x, y, z, u], %s, %s, complete) satisfy;\n"
    vsel valsel

let picks name src expect_idx =
  match F.Error.catch (fun () -> decision_of src) with
  | Error e ->
      incr failures;
      Printf.printf "FAIL %s: refused: %s\n" name (F.Error.to_string e)
  | Ok None ->
      incr failures;
      Printf.printf "FAIL %s: the annotation was dropped entirely\n" name
  | Ok (Some d) ->
      if Var.to_int d.Search.d_var = expect_idx then Printf.printf "ok   %s\n" name
      else (
        incr failures;
        Printf.printf "FAIL %s: decided variable index %d, expected %d\n" name
          (Var.to_int d.Search.d_var) expect_idx)

let test_search_strategies () =
  (* (a) The four variable selections, on ONE model, each naming a different variable.
     Run as a group so that a change which collapsed two of them would fail loudly
     rather than pass three assertions and one tautology. *)
  picks "M7-T9: input_order decides w (the array's first element)"
    (quad "input_order" "indomain_min")
    0;
  picks "M7-T9: first_fail decides y (the smallest domain)"
    (quad "first_fail" "indomain_min")
    2;
  picks "M7-T9: smallest decides x (the smallest domain MINIMUM)"
    (quad "smallest" "indomain_min")
    1;
  picks "M7-T9: largest decides z (the largest domain MAXIMUM, not the largest minimum)"
    (quad "largest" "indomain_min")
    3;
  (* (b) The three value choices, all on the SAME variable, so that the only thing that
     varies is the split. `smallest` pins the variable to x (0..6), and:

       indomain_min   splits at lo = 0,        low side first
       indomain_max   splits at hi - 1 = 5,    high side first
       indomain_split splits at the RANGE MIDPOINT 0 + (6 - 0) / 2 = 3, low side first

     3 is distinct from both, which is what makes this evidence rather than a
     coincidence: a build that quietly aliased indomain_split to either of the other two
     would fail here. *)
  let vals name valsel expect_split expect_high =
    match F.Error.catch (fun () -> decision_of (quad "smallest" valsel)) with
    | Error e ->
        incr failures;
        Printf.printf "FAIL %s: refused: %s\n" name (F.Error.to_string e)
    | Ok None ->
        incr failures;
        Printf.printf "FAIL %s: the annotation was dropped entirely\n" name
    | Ok (Some d) ->
        check name
          (Var.to_int d.Search.d_var = 1
          && d.Search.d_split = expect_split
          && d.Search.d_high_first = expect_high)
  in
  vals "M7-T9: indomain_min splits x at lo, low-first" "indomain_min" 0 false;
  vals "M7-T9: indomain_max splits x at hi - 1, high-first" "indomain_max" 5 true;
  vals "M7-T9: indomain_split bisects x at the range midpoint, low-first" "indomain_split"
    3 false;
  (* (c) INDOMAIN_SPLIT ON A DOMAIN WITH HOLES -- the one place a naive implementation is
     quietly wrong, and the reason this assertion runs the engine first.

     `var 0..6: x` with `int_ne(x, 3)` propagates to lo = 0, hi = 6 and an INTERIOR HOLE
     at 3. Two answers are then available and they differ:

       the RANGE midpoint          lo + (hi - lo) / 2                   = 3   <- correct
       the MEDIAN of the VALUES    {0,1,2,4,5,6}, lower middle element  = 2

     The second is `indomain_median`'s quantity, not `indomain_split`'s: MiniZinc says
     "bisect the domain", which is the interval bisection Gecode's INT_VAL_SPLIT_MIN
     performs. So 3 is the assertion, and it also happens to land ON the hole -- which is
     legal and is the M1-T55 case: [Domain.settle] walks the pushed bound past 3 to 2, so
     the decision lands strictly stronger than the order literal its nogood negates.
     test/models/search_split_hole_unsat.fzn is that case end to end with its proof
     checked, and test_hole_split_sweep in test/unit/test_engine.ml is the exhaustive
     sweep over every such shape. *)
  (match
     F.Error.catch (fun () ->
         let m =
           F.Builder.of_string ~file:"<t>"
             "var 0..6: x;\n\
              var 0..6: y;\n\
              constraint int_ne(x, 3);\n\
              constraint int_le(y, 6);\n\
              solve :: int_search([x, y], input_order, indomain_split, complete) satisfy;\n"
         in
         let c = F.Compile.compile m in
         let store = c.F.Compile.store in
         let outcome = Baguette_core.Engine.propagate c.F.Compile.engine store in
         let d0 = Baguette_core.Store.get store (Var.of_int 0) in
         let order =
           match c.F.Compile.order with Some o -> o | None -> Search.spec_order
         in
         (outcome, d0, Search.as_split (order store [| Var.of_int 0; Var.of_int 1 |])))
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T9 (c): the holey model was refused: %s\n"
        (F.Error.to_string e)
  | Ok (_, d0, d) ->
      check "M7-T9 (c): int_ne left an interior hole to split across"
        (Baguette_core.Domain.lo d0 = 0
        && Baguette_core.Domain.hi d0 = 6
        && (not (Baguette_core.Domain.mem d0 3))
        && Baguette_core.Domain.size d0 = 6);
      check
        "M7-T9 (c): indomain_split takes the RANGE midpoint 3 across a hole, not the \
         value median 2"
        (Var.to_int d.Search.d_var = 0
        && d.Search.d_split = 3 && not d.Search.d_high_first));
  (* (d) `indomain_median`, WHICH M7-T9 REFUSED AND M7-T12 BUILT (D-0077).
     Asserted on the DECISION, and specifically on WHICH SHAPE of decision, because that
     is the whole of what this row changed: an interior median is an [Assign] and a
     boundary median is an ordinary [Split]. A test that checked only the answer, or only
     that the model compiled, could not tell this apart from `indomain_min`. *)
  (match
     F.Error.catch (fun () ->
         choice_of
           "var 1..9: x;\n\
            solve :: int_search([x], input_order, indomain_median, complete) satisfy;\n")
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T12 (d): indomain_median was refused: %s\n"
        (F.Error.to_string e)
  | Ok None | Ok (Some (Search.Split _)) ->
      incr failures;
      print_endline
        "FAIL M7-T12 (d): indomain_median over 1..9 must ASSIGN the median 5, not split"
  | Ok (Some (Search.Assign a)) ->
      check "M7-T12 (d): indomain_median over 1..9 assigns the LOWER MEDIAN 5"
        (Var.to_int a.Search.a_var = 0 && a.Search.a_value = 5));
  (* The boundary arm, and it is not a nicety: the assignment machinery must be reached
     only where the one-literal shape genuinely cannot express the median. Over 1..2 the
     lower median is 1, which IS the lower bound, so `x <= 1` already IS `x = 1` and its
     sibling is the single literal `x >= 2` -- exactly [indomain_min]'s decision. *)
  (match
     F.Error.catch (fun () ->
         choice_of
           "var 1..2: x;\n\
            solve :: int_search([x], input_order, indomain_median, complete) satisfy;\n")
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T12 (d): the boundary median was refused: %s\n"
        (F.Error.to_string e)
  | Ok None | Ok (Some (Search.Assign _)) ->
      incr failures;
      print_endline
        "FAIL M7-T12 (d): a median AT THE LOWER BOUND must be an ordinary Split, not an \
         assignment -- the two-level shape is for interior values only"
  | Ok (Some (Search.Split d)) ->
      check
        "M7-T12 (d): a median at the lower bound is the ordinary one-literal split, the \
         same decision indomain_min makes"
        (Var.to_int d.Search.d_var = 0
        && d.Search.d_split = 1 && not d.Search.d_high_first));
  (* And the value-median/range-midpoint distinction, over the SAME holey domain (c)
     uses -- which is why this one runs the ENGINE first, exactly as (c) does: the hole
     is put there by `int_ne`'s propagation and is not in the declared domain. 0..6 with
     3 removed has values {0,1,2,4,5,6}, whose lower median is 2, where (c) has just
     asserted that `indomain_split` takes the range midpoint 3. The two annotations must
     disagree here or one of them is reading the wrong quantity -- and 2 is strictly
     interior, so this is also an ASSIGN across a hole. *)
  (match
     F.Error.catch (fun () ->
         let m =
           F.Builder.of_string ~file:"<t>"
             "var 0..6: x;\n\
              var 0..6: y;\n\
              constraint int_ne(x, 3);\n\
              constraint int_le(y, 6);\n\
              solve :: int_search([x, y], input_order, indomain_median, complete) satisfy;\n"
         in
         let c = F.Compile.compile m in
         let store = c.F.Compile.store in
         ignore (Baguette_core.Engine.propagate c.F.Compile.engine store);
         let order =
           match c.F.Compile.order with Some o -> o | None -> Search.spec_order
         in
         order store [| Var.of_int 0; Var.of_int 1 |])
   with
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T12 (d): the holey median model was refused: %s\n"
        (F.Error.to_string e)
  | Ok (Search.Assign a) ->
      check
        "M7-T12 (d): indomain_median counts VALUES across a hole -- the lower median of \
         {0,1,2,4,5,6} is 2, where indomain_split takes the range midpoint 3"
        (Var.to_int a.Search.a_var = 0 && a.Search.a_value = 2)
  | Ok (Search.Split _) ->
      incr failures;
      print_endline
        "FAIL M7-T12 (d): the holey median must be an interior assignment at 2");
  (* And the two strategies that remain unsupported are still refused, at full strength.
     `dom_w_deg` and `indomain_random` are among the rest of what MiniZinc defines; they
     must not have been swept into a catch-all while the four above were added (M7-T19
     shipped `anti_first_fail`, which used to stand here). *)
  (* M7-T19 shipped `anti_first_fail`; the example moved to `dom_w_deg`, which is still
     unsupported. Same assertion, same strength. *)
  reject "M7-T9: dom_w_deg is still refused" ~line:2
    ~src:
      "var 1..9: x;\n\
       solve :: int_search([x], dom_w_deg, indomain_min, complete) satisfy;\n"
    ~needles:[ "unsupported variable-selection strategy"; "dom_w_deg" ];
  reject "M7-T9: indomain_random is still refused" ~line:2
    ~src:
      "var 1..9: x;\n\
       solve :: int_search([x], input_order, indomain_random, complete) satisfy;\n"
    ~needles:[ "unsupported value-choice strategy"; "indomain_random" ]

(* ================================================ M7-T19: the corpus refusals (D-0083)

   Three widenings of the accepted subset, each the corpus run of D-0079 asked for. *)

let infer_dom name src var expect =
  match F.Error.catch (fun () -> F.Builder.of_string ~file:"<t>" src) with
  | Error e ->
      incr failures;
      Printf.printf "FAIL %s: refused: %s\n" name (F.Error.to_string e)
  | Ok m -> (
      match M.find_var m var with
      | None ->
          incr failures;
          Printf.printf "FAIL %s: no variable `%s`\n" name var
      | Some i ->
          let got = (M.var m i).M.v_dom in
          if got = expect then Printf.printf "ok   %s\n" name
          else (
            incr failures;
            Printf.printf "FAIL %s: `%s` has domain %s, expected %s\n" name var
              (M.string_of_domain got) (M.string_of_domain expect)))

let test_m7_t19 () =
  (* (a) `indomain` IS `indomain_min`: the builder maps the spelling, so the model it
     produces is the same model, and the decision is the same decision. *)
  let ann vl =
    Printf.sprintf
      "var 0..5: x;\nsolve :: int_search([x], input_order, %s, complete) satisfy;\n" vl
  in
  (match
     F.Error.catch (fun () ->
         ( (F.Builder.of_string ~file:"<t>" (ann "indomain")).M.search,
           (F.Builder.of_string ~file:"<t>" (ann "indomain_min")).M.search ))
   with
  | Ok (a, b) ->
      check "M7-T19 (a): `indomain` builds the same search as `indomain_min`"
        (a = b && a = [ M.Int_search ([ 0 ], M.Input_order, M.Indomain_min) ])
  | Error e ->
      incr failures;
      Printf.printf "FAIL M7-T19 (a): refused: %s\n" (F.Error.to_string e));
  (* (b) anti_first_fail on the M7-T9 quad: sizes w 5, x 7, y 2, z 5, u 2, so the
     largest domain is x. *)
  picks "M7-T19 (b): anti_first_fail decides x (the largest domain)"
    (quad "anti_first_fail" "indomain_min")
    1;
  (* (b2) ITS TIE-BREAK IS first_fail's: the earliest candidate wins. In the phase the
     candidates are the ANNOTATION's order, so writing [a, c, b] with b and c tied at
     size 5 must pick c -- the earliest in the array, not the earliest declared (b) and
     not the last of the tied ones (which a reversed first_fail ordering would give). *)
  picks "M7-T19 (b2): anti_first_fail breaks a tie toward the earliest in the array"
    "var 0..2: a;\n\
     var 0..4: b;\n\
     var 0..4: c;\n\
     solve :: int_search([a, c, b], anti_first_fail, indomain_min, complete) satisfy;\n"
    2;
  (* (b3) The selector itself, on a hand-built store, with no front end in the way. *)
  let store =
    Baguette_core.Store.create ~names:[| "p"; "q"; "r"; "s" |]
      ~domains:
        [|
          Baguette_core.Domain.make 0 3;
          Baguette_core.Domain.make 0 6;
          Baguette_core.Domain.make 1 7;
          Baguette_core.Domain.make 0 1;
        |]
  in
  let pick cands =
    Var.to_int (Search.anti_first_fail store (Array.of_list (List.map Var.of_int cands)))
  in
  check "M7-T19 (b3): anti_first_fail picks the largest of distinct sizes"
    (pick [ 0; 3; 1 ] = 1);
  check "M7-T19 (b3): ... and the first of tied sizes, in the order given"
    (pick [ 0; 1; 2 ] = 1 && pick [ 2; 1; 0 ] = 2);
  check "M7-T19 (b3): first_fail on the same store picks the smallest"
    (Var.to_int
       (Search.first_fail store (Array.of_list (List.map Var.of_int [ 0; 1; 3 ])))
    = 3);
  (* (c) BOUNDS INFERENCE, one assertion per rule, each the EXACT domain. A rule that
     derived something weaker would fail as surely as one that derived something wrong. *)
  infer_dom "M7-T19 (c): int_lin_eq defines s = x + y over 1..3 -> 2..6"
    "var 1..3: x;\n\
     var 1..3: y;\n\
     var int: s;\n\
     constraint int_lin_eq([1, 1, -1], [x, y, s], 0);\n\
     solve satisfy;\n"
    "s"
    (M.Drange (2, 6));
  infer_dom "M7-T19 (c): a negative, non-unit coefficient rounds OUTWARD"
    "var 0..7: x;\n\
     var int: s;\n\
     constraint int_lin_eq([1, -2], [x, s], 1);\n\
     solve satisfy;\n"
    "s"
    (M.Drange (0, 3));
  infer_dom "M7-T19 (c): int_lin_le from both sides of two rows"
    "var 0..4: x;\n\
     var int: s;\n\
     constraint int_lin_le([1, 1], [x, s], 9);\n\
     constraint int_lin_le([-1, -1], [x, s], -2);\n\
     solve satisfy;\n"
    "s"
    (M.Drange (-2, 9));
  infer_dom "M7-T19 (c): int_le / int_lt and a CHAIN through another undomained var"
    "var 3..5: x;\n\
     var int: s;\n\
     var int: t;\n\
     constraint int_lt(t, s);\n\
     constraint int_le(s, x);\n\
     constraint int_le(x, t);\n\
     constraint int_le(1, t);\n\
     solve satisfy;\n"
    "t"
    (M.Drange (3, 4));
  infer_dom "M7-T19 (c): int_eq aliases a bounded variable"
    "var 2..4: x;\nvar int: s;\nconstraint int_eq(x, s);\nsolve satisfy;\n" "s"
    (M.Drange (2, 4));
  infer_dom "M7-T19 (c): bool2int gives 0..1"
    "var bool: b;\nvar int: s;\nconstraint bool2int(b, s);\nsolve satisfy;\n" "s"
    (M.Drange (0, 1));
  infer_dom "M7-T19 (c): int_abs gives 0..max|x|"
    "var -5..3: x;\nvar int: z;\nconstraint int_abs(x, z);\nsolve satisfy;\n" "z"
    (M.Drange (0, 5));
  infer_dom "M7-T19 (c): int_times gives the four-corner product"
    "var -2..3: x;\n\
     var 1..4: y;\n\
     var int: z;\n\
     constraint int_times(x, y, z);\n\
     solve satisfy;\n"
    "z"
    (M.Drange (-8, 12));
  infer_dom "M7-T19 (c): int_div gives |q| <= max|x|"
    "var -3..7: x;\n\
     var -2..2: y;\n\
     var int: q;\n\
     constraint int_div(x, y, q);\n\
     solve satisfy;\n"
    "q"
    (M.Drange (-7, 7));
  infer_dom "M7-T19 (c): array_int_element gives the array's value range"
    "var 1..3: i;\n\
     var int: c;\n\
     constraint array_int_element(i, [4, -1, 9], c);\n\
     solve satisfy;\n"
    "c"
    (M.Drange (-1, 9));
  infer_dom "M7-T19 (c): an element INDEX with no domain is 1..|a|"
    "var int: i;\n\
     var 0..9: c;\n\
     constraint array_int_element(i, [4, -1, 9], c);\n\
     solve satisfy;\n"
    "i"
    (M.Drange (1, 3));
  infer_dom "M7-T19 (c): crossed bounds declare the hull (the model is UNSAT)"
    "var 1..3: x;\n\
     var 1..3: y;\n\
     var int: s;\n\
     constraint int_lin_eq([1, 1, -1], [x, y, s], 0);\n\
     constraint int_le(7, s);\n\
     solve satisfy;\n"
    "s"
    (M.Drange (6, 7));
  (* The case split: `if c then x = e else x = 0`, as MiniZinc writes it (seen in
     2025_work-task-variation). x is in the hull of e's bounds and 0. *)
  let ite extra =
    "var bool: c;\n\
     var bool: p1;\n\
     var bool: p2;\n\
     var 2..5: e;\n\
     var int: x;\n\
     constraint int_eq_reif(x, e, p1);\n\
     constraint int_eq_reif(x, 0, p2);\n\
     constraint bool_clause([p1], [c]);\n" ^ extra ^ "solve satisfy;\n"
  in
  infer_dom "M7-T19 (c): case split -- if c then x = e else x = 0 gives the hull 0..5"
    (ite "constraint bool_clause([c, p2], []);\n")
    "x"
    (M.Drange (0, 5));
  reject "M7-T19 (c): case split -- one side alone bounds nothing" ~line:5 ~src:(ite "")
    ~needles:[ "`x`"; "could not bound it" ];
  infer_dom "M7-T19 (c): case split -- an impossible side leaves the other alone"
    "var bool: c;\n\
     var bool: p1;\n\
     var bool: p2;\n\
     var bool: p3;\n\
     var int: x;\n\
     constraint int_eq_reif(x, 1, p1);\n\
     constraint int_eq_reif(x, 2, p3);\n\
     constraint int_eq_reif(x, 7, p2);\n\
     constraint bool_clause([p1], [c]);\n\
     constraint bool_clause([p3], [c]);\n\
     constraint bool_clause([c, p2], []);\n\
     solve satisfy;\n"
    "x"
    (M.Drange (7, 7));
  (* An alias needs no domain of its own and is no longer refused. *)
  infer_dom "M7-T19 (c): `var int: s = x;` is an alias, not an undomained variable"
    "var 1..3: x;\nvar int: s = x;\nsolve satisfy;\n" "x"
    (M.Drange (1, 3));
  (* A declared domain is READ, never tightened, however much the constraints imply. *)
  infer_dom "M7-T19 (c): a declared domain is not tightened by inference"
    "var 0..9: x;\n\
     var int: s;\n\
     constraint int_lin_eq([1, -1], [x, s], 0);\n\
     constraint int_le(x, 2);\n\
     solve satisfy;\n"
    "x"
    (M.Drange (0, 9));
  (* (d) The refusal that remains: a variable inference cannot bound, at full strength --
     it names the variable, says inference was tried, and lists its neighbours with what
     inference knew about them. Positioned on the DECLARATION, line 2. *)
  reject "M7-T19 (d): one-sided inference is still a refusal" ~line:2
    ~src:"var 1..3: x;\nvar int: z;\nconstraint int_le(x, z);\nsolve satisfy;\n"
    ~needles:
      [
        "`z`";
        "no domain";
        "bounds inference";
        "could not bound it";
        "inferred lower bound 1, upper bound none";
        "`x` (1..3)";
        "machine-word range";
      ];
  reject "M7-T19 (d): an unbounded neighbour is named as unbounded" ~line:2
    ~src:
      "var 1..3: x;\n\
       var int: z;\n\
       var int: w;\n\
       constraint int_lin_eq([1, 1, -1], [x, w, z], 0);\n\
       solve satisfy;\n"
    ~needles:[ "`z`"; "`w` (unbounded"; "1 other undomained variable" ];
  (* M7-T29, the `connect__0086_02` shape: a size bounded only BELOW and minimised through
     a cost row. The model's solution set is unbounded in it, so SPEC 2.1's soundness
     clause admits no upper bound; capping it from the objective is a dominance argument,
     not inference, and stays refused until the user decides otherwise. *)
  reject "M7-T29: bounded below and minimised is still a refusal" ~line:2
    ~src:
      "var 1..3: x;\n\
       var int: len;\n\
       var int: cost;\n\
       constraint int_le(x, len);\n\
       constraint int_lin_eq([1, -1], [cost, len], 0);\n\
       solve minimize cost;\n"
    ~needles:
      [
        "`len`";
        "could not bound it";
        "inferred lower bound 1, upper bound none";
        "`cost` (unbounded";
      ];
  (* A reified row implies no bound -- it may be false -- and must not be read as one. *)
  reject "M7-T19 (d): a reified comparison is not read as a bound" ~line:2
    ~src:
      "var bool: r;\n\
       var int: z;\n\
       constraint int_le_reif(z, 3, r);\n\
       constraint int_le_reif(0, z, r);\n\
       solve satisfy;\n"
    ~needles:[ "`z`"; "could not bound it"; "shares no bound-carrying constraint" ];
  (* (e) The OTHER strategies stay refused by name, at full strength. *)
  reject "M7-T19 (e): max_regret is still refused, and the list names anti_first_fail"
    ~line:2
    ~src:
      "var 1..9: x;\n\
       solve :: int_search([x], max_regret, indomain_min, complete) satisfy;\n"
    ~needles:
      [ "unsupported variable-selection strategy"; "`max_regret`"; "anti_first_fail" ];
  reject
    "M7-T19 (e): indomain_reverse_split is still refused, and the list names indomain"
    ~line:2
    ~src:
      "var 1..9: x;\n\
       solve :: int_search([x], input_order, indomain_reverse_split, complete) satisfy;\n"
    ~needles:
      [ "unsupported value-choice strategy"; "`indomain_reverse_split`"; "indomain (as" ]

(* ============================== M7-T9: what indomain_split COSTS in the proof

   docs/ROADMAP.md's M7-T9 row predicted that `indomain_split` would be CHEAPER to
   justify than `indomain_min`, on the argument that it branches on an ORDER LITERAL and
   the order encoding is built out of exactly those (D-0028). The row asked for the claim
   to be measured rather than asserted. It is measured here, and IT DOES NOT HOLD -- on
   this model `indomain_split` is DEARER, and the reason the prediction failed is more
   useful than the prediction.

   THE PREDICTION IS ABOUT THE WRONG QUANTITY. Every decision this solver makes is
   already one order literal: `Search.branch` writes `x_ge_(k+1)` for `indomain_min`,
   `indomain_max` and `indomain_split` alike, and neither the bridge (M1-T55) nor the
   nogood is shaped by where k sits inside [lo, hi). So the PER-DECISION cost of the three
   is identical by construction, and there was never a saving available there. What a
   value choice changes is the TREE: how many decisions get made, and how deep.

   So the comparison is a tree comparison wearing proof-sized units, and which way it goes
   is a property of the model, not of the encoding. Two models, both measured while
   writing this:

     (i)  every sum of x + y forbidden (a flat refutation -- the first decision on x
          fixes it, which wipes y whatever the decision was). The two searches are
          isomorphic: 271 derivation lines and 45 opened levels EACH at width 16, and the
          proofs differ by 105 bytes of literal spelling and nothing else.
     (ii) the model below, whose only solution sits at the TOP of x's domain. Here
          `indomain_min` walks a spine and finds it last; `indomain_split` bisects, which
          costs internal nodes the spine does not have, and the low half it explores first
          is entirely fruitless. Split loses.

   The honest general statement is therefore: `indomain_split` costs the same per
   decision and a different number of decisions, and on a model whose answer the spine
   reaches early the bisection's extra internal nodes are a NET LOSS in proof size. The
   assertion below is on the DIRECTION, with both numbers printed, so that a future
   session that flips it learns something rather than merely going red. *)

let cmp_src valsel =
  let b = Buffer.create 1024 in
  Buffer.add_string b "var 0..15: x :: output_var;\nvar 0..15: y :: output_var;\n";
  (* Every sum from 0 to 29 forbidden, so x = y = 15 is the one solution -- and it is the
     LAST value `indomain_min` reaches. int_lin_ne is value-consistent, so none of these
     rows prunes anything until one of the two variables is fixed: the tree is real. *)
  for s = 0 to 29 do
    Buffer.add_string b (Printf.sprintf "constraint int_lin_ne([1, 1], [x, y], %d);\n" s)
  done;
  Buffer.add_string b
    (Printf.sprintf "solve :: int_search([x, y], input_order, %s, complete) satisfy;\n"
       valsel);
  Buffer.contents b

(* Solve one of them to a real .opb/.pbp pair, run veripb over it, and report the two
   sizes. [None] for the checker is a FAILURE at the call site, never a skip (M1-T18). *)
let cmp_run dir tag valsel =
  let m = F.Builder.of_string ~file:tag (cmp_src valsel) in
  let c = F.Compile.compile m in
  let opb = Filename.concat dir (tag ^ ".opb")
  and pbp = Filename.concat dir (tag ^ ".pbp") in
  let oc = open_out opb in
  Baguette_proof.Encoding.write_opb c.F.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Baguette_proof.Writer.create ~audit:true oc in
  Baguette_proof.Encoding.start_proof c.F.Compile.encoding writer;
  let ctx = Baguette_core.Justify.create ~writer ~encoding:c.F.Compile.encoding in
  let check_asn assignment =
    let values = Array.make (F.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) assignment;
    F.Model.check_assignment m values
  in
  let order = match c.F.Compile.order with Some o -> o | None -> Search.spec_order in
  let outcome =
    Search.solve ~engine:c.F.Compile.engine ~store:c.F.Compile.store ~ctx ~check:check_asn
      ~order ()
  in
  close_out oc;
  let ic = open_in_bin pbp in
  let proof = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let lines = String.split_on_char '\n' proof in
  (* A DERIVATION LINE is one that mints a constraint id, which in this writer's output
     is the labelled form `@cN <rule> ...`. Counting those rather than all lines keeps
     comments, deletions and the header out of the number. *)
  let derivations =
    List.length
      (List.filter (fun l -> String.length l > 2 && l.[0] = '@' && l.[1] = 'c') lines)
  in
  (outcome, opb, pbp, String.length proof, derivations)

let test_split_vs_min_proof_size () =
  let dir = Filename.temp_file "baguette_m7t9" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let o_min, opb_min, pbp_min, bytes_min, der_min = cmp_run dir "min" "indomain_min" in
  let o_spl, opb_spl, pbp_spl, bytes_spl, der_spl =
    cmp_run dir "split" "indomain_split"
  in
  (* Same problem, same answer, whichever way the tree was walked. A value choice that
     changed the ANSWER would be a soundness bug, not a heuristic. *)
  let sat = function Search.Sat _ -> true | _ -> false in
  check "M7-T9: indomain_min and indomain_split agree on the answer"
    (sat o_min && sat o_spl);
  (* Both proofs are checked. A size comparison between two artefacts nobody verified
     would be a comparison of two guesses. *)
  (match Baguette_proof.Checker.find () with
  | None ->
      incr failures;
      print_endline
        "FAIL M7-T9: veripb not found -- NEITHER proof in the size comparison was \
         checked. Do not treat this as a pass."
  | Some veripb ->
      let run opb pbp =
        Sys.command
          (Printf.sprintf "%s %s %s > /dev/null 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp))
        = 0
      in
      check "M7-T9: veripb accepts the indomain_min proof" (run opb_min pbp_min);
      check "M7-T9: veripb accepts the indomain_split proof" (run opb_spl pbp_spl));
  Printf.printf
    "     M7-T9 proof cost, x,y in 0..15, only solution at the top of x:\n\
    \       indomain_min   %d bytes, %d derivation lines\n\
    \       indomain_split %d bytes, %d derivation lines\n"
    bytes_min der_min bytes_spl der_spl;
  (* THE FINDING, asserted. If this goes red, indomain_split has become the cheaper of
     the two on this model -- which would be a real change in the search or the learning
     and is worth understanding before the assertion is flipped. Do not flip it to match
     new numbers without saying what moved. *)
  check
    "M7-T9: indomain_split's proof is NOT cheaper than indomain_min's -- the roadmap's \
     prediction is refuted"
    (bytes_spl >= bytes_min && der_spl >= der_min);
  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [ opb_min; pbp_min; opb_spl; pbp_spl ];
  try Sys.rmdir dir with _ -> ()

(* ============================================================================== main *)

let () =
  (match models_dir with
  | None ->
      incr failures;
      print_endline
        "FAIL could not locate test/models/ from the current directory or the executable \
         path; the shipped-model assertions did not run"
  | Some d -> Printf.printf "(models from %s)\n" d);
  if models_dir <> None then (
    test_trivial_sat ();
    test_trivial_unsat ();
    test_lin_sat ();
    test_lin_unsat ();
    test_ne_sat ());
  test_kitchen_sink ();
  test_window_straddle ();
  test_int_literals ();
  test_many_variables ();
  test_misc_accepts ();
  test_constant_folding ();
  test_rejections ();
  test_search_constants ();
  test_search_strategies ();
  test_m7_t19 ();
  test_split_vs_min_proof_size ();
  test_m22t3_constant_fold ();
  (* M7-T1. The inversion first -- it is the change -- then the control, which runs
     every pre-M7 assertion under an explicit --max-order-width=10000. *)
  test_width_cap_default ();
  test_width_warning ();
  test_width_cap_compile_default ();
  with_width_limit (Some cap) test_width_cap_boundary;
  with_width_limit (Some cap) test_width_cap_compile;
  check_str "error rendering carries file:line:col" ~expected:"<t>:2:12: error: boom"
    ~actual:(F.Error.to_string { F.Error.pos = F.Pos.make "<t>" 2 12; msg = "boom" });
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nflatzinc unit tests passed"
