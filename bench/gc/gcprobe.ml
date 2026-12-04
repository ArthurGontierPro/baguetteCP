(* Which Gc.control fields does OCaml 5.1.1 read from OCAMLRUNPARAM, and which does Gc.set keep? *)
let show tag (c : Gc.control) =
  Printf.printf
    "%s: s(minor_heap_size)=%d i(major_heap_increment)=%d o(space_overhead)=%d v=%d \
     O(max_overhead)=%d l(stack_limit)=%d a(allocation_policy)=%d w(window_size)=%d \
     M(custom_major_ratio)=%d m(custom_minor_ratio)=%d n(custom_minor_max_size)=%d\n"
    tag c.minor_heap_size c.major_heap_increment c.space_overhead c.verbose c.max_overhead
    c.stack_limit c.allocation_policy c.window_size c.custom_major_ratio
    c.custom_minor_ratio c.custom_minor_max_size

let () =
  show "startup" (Gc.get ());
  let c = Gc.get () in
  Gc.set
    {
      c with
      Gc.major_heap_increment = 12345;
      max_overhead = 77;
      allocation_policy = 1;
      window_size = 9;
      space_overhead = 61;
      minor_heap_size = 524288;
      custom_major_ratio = 33;
    };
  show "after Gc.set" (Gc.get ())
