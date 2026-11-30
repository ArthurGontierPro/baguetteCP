(* Writing the .opb model file.

   A PB constraint is  sum_i a_i * l_i  >=  b,  written

       a1 l1 a2 l2 ... >= b ;

   Equalities would use '=' instead of '>=', but no written row is one: a labelled row
   must be a single constraint, so [output_row] refuses `=` and [Encoding] posts an
   equality as two `>=` rows. VeriPB loads every constraint in this file
   with the [f] rule, which gives them ids 1..n in the order they appear here; that
   order is therefore part of the interface between this module and [Writer], and
   [Encoding] is what keeps the two in step. See invariant I-X5 (the .opb is written
   before any .pbp rule cites it, and its constraint count matches the [f] line).

   Under `--proof-comments` the body also carries `*` comment lines for a reader (a
   variable's meaning before its rows, a linear row over the integers before it, D-0290).
   [Encoding] writes them between rows; they change no count, id or label.

   Naming of the Boolean variables is normative and lives in [Lit]; see
   docs/PROOF-FORMAT.md section 3. *)

type term = int * Lit.t
type relation = Ge | Eq
type constr = { terms : term list; rel : relation; rhs : int }

let ge terms rhs = { terms; rel = Ge; rhs }
let eq terms rhs = { terms; rel = Eq; rhs }

(* A clause  l1 \/ ... \/ lk  is the PB constraint  1 l1 + ... + 1 lk >= 1. *)
let clause lits = ge (List.map (fun l -> (1, l)) lits) 1

(* sum a_i l_i <= b  is  sum (-a_i) l_i >= -b. *)
let le terms rhs = ge (List.map (fun (a, l) -> (-a, l)) terms) (-rhs)

(* An equality line in the .opb is *two* constraints to the checker: it splits
   [= b] into [>= b] and [<= b], which shifts every later constraint id. The [f]
   rule's count and therefore every id in the proof depends on this, so it is the
   count that goes in the header. [Encoding] refuses to emit equalities at all, for
   the same reason. *)
let checker_count c = match c.rel with Ge -> 1 | Eq -> 2
let n_checker_constraints cs = List.fold_left (fun n c -> n + checker_count c) 0 cs
let terms c = c.terms
let relation c = c.rel
let rhs c = c.rhs
let lits c = List.map snd c.terms
let map_terms f c = { c with terms = List.map f c.terms }

(* Merge repeated variables and drop zero coefficients.

   a x + b ~x  =  a x + b (1 - x)  =  (a - b) x + b, so the b moves to the
   right-hand side. Callers that build constraints by concatenation want this;
   [write] does not apply it for them, because the emission order and the exact
   shape of a model constraint are things a proof step may depend on. *)
(* M6-T13 (D-0087): the name-keyed tables below are [Names], a [string]-specialised
   [Hashtbl] -- [String.equal] instead of the polymorphic [compare] the generic table
   probes with (D-0085 measured [compare_val]/[caml_hash] ~10 % self on a wide compile),
   and [Hashtbl.hash] exactly as before. THE KEY IS STILL THE RENDERED NAME, and that is
   deliberate: [Lit.sanitize] is not injective, so two distinct [Lit.pbvar]s can render to
   one OPB variable, and merging them by name is what these functions have always done.
   Keying on the [pbvar] would be faster still and would change that semantics; it is not
   done without an argument that no two live owners collide (D-0087). Nothing here
   iterates a table -- every output order comes from an explicit list -- so swapping the
   table cannot move a byte. *)
module Names = Hashtbl.Make (struct
  type t = string

  let equal = String.equal
  let hash (s : string) = Hashtbl.hash s
end)

let normalise_by_name c =
  let coef = Names.create 16 in
  let order = ref [] in
  let rhs = ref c.rhs in
  List.iter
    (fun (a, (l : Lit.t)) ->
      let key = Lit.var_name l.Lit.v in
      let prev =
        match Names.find_opt coef key with
        | Some (p, _) -> p
        | None ->
            order := (key, l.Lit.v) :: !order;
            0
      in
      (* a * ~v = a - a * v, so the constant a moves to the right-hand side. *)
      let delta = if l.Lit.positive then a else -a in
      if not l.Lit.positive then rhs := !rhs - a;
      Names.replace coef key (prev + delta, l.Lit.v))
    c.terms;
  let terms =
    List.rev !order
    |> List.filter_map (fun (key, _) ->
           let a, v = Names.find coef key in
           if a = 0 then None
           else if a > 0 then Some (a, Lit.pos v)
           else (
             (* a * v = a + (-a) * ~v  with a < 0: the constant a moves right. *)
             rhs := !rhs - a;
             Some (-a, Lit.neg v)))
  in
  { terms; rel = c.rel; rhs = !rhs }

(* M11-complexity-T7 (D-0143): the same function without the table when it would merge
   nothing. On 2014 openshop_gp10-4 the 3 600 big-M rows of its 1 800 [int_lin_le_reif]
   are 20 000 terms each, all over distinct names, and [normalise_by_name] rendered every
   name, hashed it end to end and grew a 32 768-bucket table per row to learn that: with
   the minor heap overflowing into the major one on every row, that was most of the 762 G
   instructions D-0140 measured before node 1.

   WHEN THE TABLE MERGES NOTHING. Two terms share an entry iff their rendered names are
   equal, and [Lit.render] is injective on (sanitised owner, kind, value) -- the argument
   is [Encoding.Occurs]'s, and [Encoding] already counts the header's names on it. So
   [distinct_names] splits the terms into RUNS (consecutive terms whose owner is the same
   string, physically, of one kind, with strictly increasing values: distinct by
   construction, and a whole variable's block of a linear row is one), and checks that no
   two runs of the same sanitised owner and kind overlap as intervals. One sanitise and
   one hash per run instead of a render and a hash per term. An owner with more than
   [max_runs] runs answers "not shown distinct", which only sends the row to the table.

   WHAT THE FAST PATH RETURNS. With every name distinct, [normalise_by_name]'s entry for
   a term is that term's own [delta] and its own [pbvar], its output order is the input
   order, and its right-hand side moves by [a] for a negated input and by the coefficient
   for a negative entry. [normalise_distinct] does exactly those moves in one pass: the
   same terms, the same order, the same coefficients and the same right-hand side
   (integer addition commutes, wrapped or not, and [Encoding]'s computability guard keeps
   it from wrapping anyway). A positive input with a positive coefficient is returned as
   the same [Lit.t] rather than a fresh [Lit.pos] of its [pbvar]; the two are equal.
   test/unit/test_proof.ml pins both functions to each other on rows with and without
   merges. *)
let max_runs = 8

let distinct_names terms =
  match terms with
  | [] | [ _ ] -> true
  | (_, (l0 : Lit.t)) :: rest0 ->
      let runs : (int * int * int) list Names.t = Names.create 8 in
      let close x kind lo hi =
        let key = Lit.sanitize x in
        let prev = match Names.find_opt runs key with Some r -> r | None -> [] in
        if List.length prev >= max_runs then false
        else if List.exists (fun (k, a, b) -> k = kind && a <= hi && lo <= b) prev then
          false
        else (
          Names.replace runs key ((kind, lo, hi) :: prev);
          true)
      in
      let rec go x kind lo hi = function
        | [] -> close x kind lo hi
        | (_, (l : Lit.t)) :: rest ->
            let y = Lit.owner l.Lit.v
            and k = Lit.kind_rank l.Lit.v
            and v = Lit.value l.Lit.v in
            if y == x && k = kind && v > hi then go x kind lo v rest
            else close x kind lo hi && go y k v v rest
      in
      let v0 = Lit.value l0.Lit.v in
      go (Lit.owner l0.Lit.v) (Lit.kind_rank l0.Lit.v) v0 v0 rest0

let normalise_distinct c =
  let rhs = ref c.rhs in
  let terms =
    List.filter_map
      (fun (a, (l : Lit.t)) ->
        let delta =
          if l.Lit.positive then a
          else (
            rhs := !rhs - a;
            -a)
        in
        if delta = 0 then None
        else if delta > 0 then Some (delta, if l.Lit.positive then l else Lit.pos l.Lit.v)
        else (
          rhs := !rhs - delta;
          Some (-delta, Lit.neg l.Lit.v)))
      c.terms
  in
  { terms; rel = c.rel; rhs = !rhs }

let normalise c =
  if distinct_names c.terms then normalise_distinct c else normalise_by_name c

(* The constraint without its terminating " ;". VeriPB 3.0's [red] rule ends at the
   first ";", so its witness has to come before one: `red <body> : <witness> ;`. Every
   other use wants the terminator, which is what [constr_to_string] is. *)
(* [Printf.sprintf "%+d %s " a name], without the format interpreter (M6-T13): "%+d"
   is the decimal with its sign always written, so "+" for [a >= 0] -- "+0" included --
   and [string_of_int]'s own "-" otherwise. *)
let add_term b a l =
  if a >= 0 then Buffer.add_char b '+';
  Buffer.add_string b (string_of_int a);
  Buffer.add_char b ' ';
  Buffer.add_string b (Lit.to_string l);
  Buffer.add_char b ' '

let constr_body c =
  let b = Buffer.create 64 in
  List.iter (fun (a, l) -> add_term b a l) c.terms;
  Buffer.add_string b (match c.rel with Ge -> ">= " | Eq -> "= ");
  Buffer.add_string b (string_of_int c.rhs);
  Buffer.contents b

let constr_to_string c = constr_body c ^ " ;"

(* An objective is minimised; FlatZinc maximisation is negated by the caller. *)
type objective = { obj_terms : term list; obj_constant : int }

let objective ?(constant = 0) terms = { obj_terms = terms; obj_constant = constant }

let objective_to_string o =
  let b = Buffer.create 64 in
  Buffer.add_string b "min: ";
  List.iter (fun (a, l) -> add_term b a l) o.obj_terms;
  if o.obj_constant <> 0 then Buffer.add_string b (Printf.sprintf "%+d " o.obj_constant);
  Buffer.add_string b ";";
  Buffer.contents b

let var_names constraints =
  let seen = Names.create 64 in
  let order = ref [] in
  List.iter
    (fun c ->
      List.iter
        (fun (_, (l : Lit.t)) ->
          let n = Lit.var_name l.Lit.v in
          if not (Names.mem seen n) then (
            Names.add seen n ();
            order := n :: !order))
        c.terms)
    constraints;
  List.rev !order

(* docs/PROOF-FORMAT.md section 3: identifiers that are not valid OPB names are
   rewritten by [Lit.sanitize] and the mapping is dumped as comments at the head of
   the .opb, so that a proof can still be grepped against the model. *)
let rename_comments constraints =
  let seen = Names.create 8 in
  let acc = ref [] in
  List.iter
    (fun c ->
      List.iter
        (fun (_, (l : Lit.t)) ->
          let x = Lit.owner l.Lit.v in
          if Lit.is_renamed x && not (Names.mem seen x) then (
            Names.add seen x ();
            acc := Printf.sprintf "name %s -> %s" x (Lit.sanitize x) :: !acc))
        c.terms)
    constraints;
  List.rev !acc

(* The header must be written before the constraints and must state the true counts,
   so a caller either collects constraints first and then calls [write], or counts as it
   mints and calls [write_header] + [output_row] (M7-T27 (b), below). See invariant I-X5. *)
(* The label a constraint carries in the .opb and is cited by in the proof. See
   docs/PROOF-FORMAT.md section 2a (the 3.0 rules) and D-0023 (VeriPB 3.0 is the format,
   so rows are cited by label). It is the row's 1-based position, which
   is also the id the [f] rule gives it -- but the *point* is that the proof never has
   to rely on that agreement again, because it cites the name. *)
let label_of i = Printf.sprintf "@c%d" i

(* The STREAMED .opb (M7-T27 (b), the task that took the .opb rows out of the heap). The
   .opb in two halves, so that [Encoding] can write a row the moment it
   is minted instead of holding every row as data until the file is written (D-0123,
   family C: ~300 bytes of live heap per ladder rung, 26 M rungs on the widest
   Challenge instance). [write] below is the same two halves over a list, so the
   streamed file and the collected one are byte-identical by construction: there is
   one renderer for a row and one for the header. *)

(* Row number [i] (1-based, the id the [f] rule gives it), labelled and terminated.

   Every row is labelled (D-0023), and a labelled row must be a single constraint:
   VeriPB 3.0 refuses `@c1 ... = k ;` outright ("Expected inequality constraint"),
   because one name cannot stand for the two constraints an `=` splits into. That is
   the checker enforcing the discipline [Encoding.add_constraint] already imposes, so
   it is not a restriction added here -- but it is why an `=` row cannot reach this
   function at all. *)
(* M11-complexity-T7 (D-0143): the row is assembled in one [Buffer] and handed to the
   channel once. Written piece by piece, every piece was a C call taking the channel's
   mutex (OCaml 5), a third of the .opb's cost on openshop. The owner is sanitised once
   per run of terms naming the same string (physically), not once per literal, and the
   integers are written by [Lit.add_int] instead of through [string_of_int]. The bytes
   are [constr_to_string]'s, which test/unit/test_proof.ml checks row by row. The buffer
   is reused from row to row; it holds the longest row written so far (about 0.5 MB on
   openshop), and is shrunk back when one row has made it larger than [row_buf_keep]. *)
(* M20-pernode-T5 (D-0209): the buffer is a [Text.t], so the integers and the literal
   names are written in place, the names from [Text]'s per-owner prefixes. That cache
   replaces the run-of-one-owner memo this function kept. *)
let row_buf = Text.create 4096
let row_buf_keep = 1 lsl 22

let output_row oc i c =
  match c.rel with
  | Ge ->
      let b = row_buf in
      Text.clear b;
      (* [label_of i], without [Printf]: "@c" and the decimal. *)
      Text.string b "@c";
      Text.int b i;
      Text.char b ' ';
      List.iter
        (fun (a, (l : Lit.t)) ->
          if a >= 0 then Text.char b '+';
          Text.int b a;
          Text.char b ' ';
          Text.lit b l;
          Text.char b ' ')
        c.terms;
      Text.string b ">= ";
      Text.int b c.rhs;
      Text.string b " ;\n";
      (* The time limit before the search (D-0263, [Deadline.tick]): the row is weighed
         by its bytes before it reaches the channel, so a stop never half writes it. *)
      Deadline.tick (Text.length b);
      Text.output oc b;
      Text.shrink b ~keep:row_buf_keep
  | Eq ->
      invalid_arg
        "Opb.output_row: an `=` row cannot carry a label -- it is two constraints to the \
         checker, and one name cannot name both. Post it as two `>=` rows \
         (Encoding.add_equality)."

(* Everything above the first row: the counts, the renaming comments ([renames] is the
   `name x -> x'` lines in first-occurrence order, already rendered without the `* `),
   the caller's comments and the objective. [nvars] is the number of distinct OPB
   variable names over the rows AND the objective; [n_constraints] is the checker's
   count ([n_checker_constraints]). *)
let write_header ?objective:obj oc ~nvars ~n_constraints ~renames ~comments =
  Printf.fprintf oc "* #variable= %d #constraint= %d\n" nvars n_constraints;
  List.iter (fun s -> Printf.fprintf oc "* %s\n" s) renames;
  List.iter (fun s -> Printf.fprintf oc "* %s\n" s) comments;
  match obj with None -> () | Some o -> Printf.fprintf oc "%s\n" (objective_to_string o)

(* The collected form: count over the list, then write it. This is the REFERENCE the
   streamed writer in [Encoding] is tested against (test/unit/test_proof.ml,
   [test_m7t27_streamed_opb_is_byte_identical]). *)
let write ?objective:obj oc ~comments ~constraints =
  let names = var_names constraints in
  let obj_names =
    match obj with
    | None -> []
    | Some o -> var_names [ { terms = o.obj_terms; rel = Ge; rhs = 0 } ]
  in
  let nvars =
    let seen = Names.create 64 in
    List.iter (fun n -> Names.replace seen n ()) names;
    List.iter (fun n -> Names.replace seen n ()) obj_names;
    Names.length seen
  in
  write_header ?objective:obj oc ~nvars
    ~n_constraints:(n_checker_constraints constraints)
    ~renames:(rename_comments constraints) ~comments;
  List.iteri (fun i c -> output_row oc (i + 1) c) constraints
