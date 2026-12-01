(* --time-limit OUTSIDE THE SEARCH'S OWN STOPS. Two mechanisms, one per half of this
   file: [tick] stops the phases BEFORE the search (the parse, the compile, the .opb, the
   direct encodings; D-0263, wide domains that ignored the limit), and [poll], at the end
   of the file, stops a single search step that is long without writing proof (the 1UIP
   walk, a propagator's own loop; D-0278, the limit inside one search step). Both are a
   subtraction and a comparison when nothing is armed.

   --time-limit BEFORE THE SEARCH (M22-review-bugs, D-0263).

   The search polls its own stop (bin/main.ml's [config.stop]: every node, every 128
   propagator runs, inside a conflict's trace). Nothing before it did: the parse, the
   compile (declarations, the case split of int_times/int_div, the rows), the .opb's
   splice and [Encoding.start_proof] (the direct encodings, written into the .pbp) never
   looked at a clock, so a model whose encoding is long ignored --time-limit entirely. The
   fuzz lane's `wide` stream found 264 of 2 000 such runs (D-0258): `int_times` over a
   2^21-wide variable, no output at 100 s under `--time-limit 10`.

   THE RULE. The phases before the search call [tick] with a WEIGHT, roughly the bytes of
   work just done: a committed .opb row, a proof line (its length), a value of a direct
   encoding, a Boolean of an arithmetic ladder, a 64 KiB block of the .opb splice. Every
   [every] units of weight the clock is read once, through the closure bin/main.ml armed
   ([arm]); when it says the deadline is past, [tick] raises [Reached]. Disarmed (no
   --time-limit, and from the search on), [tick] is a subtraction and a comparison.

   WHERE [tick] IS CALLED, so that the exception never leaves a line half written: before a
   proof line enters the channel ([Writer.write_buf], before [enter]), before an .opb row
   is written ([Opb.output_row], once its buffer is built, and [Encoding.commit]), and
   between two iterations of a loop. A [Reached] therefore abandons at most a line that was
   never on the page.

   IN THE SEARCH the search's own poll stops the run at the limit; the deadline stays armed
   as a backstop, through [on_reached], and only proof lines tick there.

   WHAT A STOP HERE PRODUCES is bin/main.ml's (exit_time_limit): `=====UNKNOWN=====`, a
   `limit:` line with `at=<phase>`, exit 0, as a search cut by the limit. The proof: when
   the stop comes during [Encoding.start_proof], the .opb is complete and the .pbp is a
   valid prefix, so it is ENDED (`conclusion NONE`, [Writer.conclude_interrupted]) and the
   checker accepts it for what it claims, nothing. Before that the .opb itself is
   incomplete: there is no proof, and stderr says so (INCOMPLETE, as exit 5 and 6 do).

   THE GRACE. bin/main.ml arms the deadline at the limit PLUS [grace] seconds, so a stop
   before the search happens only when the encoding itself is long. Without it a short
   limit (the fuzz lane's `limit` stream runs `-t 1` to `-t 20` milliseconds, and process
   start-up alone is 4 ms) would stop most runs in the compile, before the .opb exists,
   and they would lose the proof a few milliseconds more would have given them; with it
   they reach the search, which stops them at its first node with an ended proof, exactly
   as before D-0263. The tolerance a user can count on is therefore: the limit plus
   [grace], plus the time between two clock reads (one per [every] units, a few
   milliseconds of work).

   GRANULARITY AND COST. [every] is 2^20 units: one clock read per MB of proof text or per
   16 K rows. A normal model's compile writes far less than that, so it reads the clock a
   handful of times; the cost on handball12 and costas13 is in D-0263 (instructions, not
   measurable). *)

exception Reached

(* bin/main.ml's test of the clock: true once the armed deadline is past. *)
let armed : (unit -> bool) option ref = ref None

(* The seconds a stop before the search waits past the limit (see THE GRACE). *)
let grace = 1.0

(* Units of weight between two clock reads. A ref only so that test_endtoend.ml can stop
   a small model's compile and proof at their first tick; nothing else sets it. *)
let every = ref (1 lsl 20)
let left = ref !every

let arm f =
  armed := Some f;
  left := !every

let disarm () = armed := None

(* What a past deadline does: raise [Reached] before the search. From the search on,
   bin/main.ml replaces it with the stop a second signal makes (end the proof where it
   stands, report, exit), the BACKSTOP for one search step too long for the search's own
   poll: an alldiff whose Hall derivations wrote 540 MB of proof in one propagator run
   overran `--time-limit 10` by 10 s and died against the memory cap (D-0263 section 4). *)
let on_reached : (unit -> unit) ref = ref (fun () -> raise Reached)

let check () =
  left := !every;
  match !armed with Some f when f () -> !on_reached () | _ -> ()

let tick n =
  left := !left - n;
  if !left < 0 then check ()

(* --time-limit INSIDE ONE SEARCH STEP (M22-review-bugs, D-0278).

   [tick] above is a backstop the search reaches only through PROOF LINES, and the search's
   own stop ([Search.config.stop]) is asked at a node's entry, every 128 propagator runs
   ([Engine.default_poll_runs]), between two trail entries of a conflict's trace and per
   elimination of PB conflict analysis. What nothing asked was a step that is long WITHOUT
   writing proof and without finishing a propagator run: the 1UIP walk ([Analysis]) on a
   conflict whose reasons are wide rows over long bound histories ran for 100 s on
   arithmetic-target 4108 under BAGUETTE_ARITH_SPLIT=bits with --no-proof (D-0276 section
   7, D-0278 section 1), and a propagator's own loop (alldiff's matching, a table's tuples,
   a cumulative's profile) is one run however long it is.

   THE RULE. A loop of the search whose length is not bounded by a constant, and whose
   iterations write no proof line, calls [poll w] with a WEIGHT, the number of elementary
   steps just done (a fact the walk met, a tuple, a value, an edge). Every [poll_every]
   units the search's stop is asked once ([poll_armed], installed by bin/main.ml for the
   search: the clock against --time-limit, and a stop signal); when it says yes, [poll]
   raises [Stop]. The engine's 128-run poll is the same rule at the granularity of whole
   runs, and stays as it was.

   WHERE [poll] MAY BE CALLED: only where the search can stop as it does between two
   propagator runs. No proof line half written (no [poll] inside the writer: that is
   [tick]'s place), no derivation half written (a propagator polls BEFORE it pushes a
   pruning whose lines it writes, or between two such pushes, never between a push and
   its lines), and no state that the stop's end of the proof reads (the trail, the writer's
   live ids, the retention database) half updated. The store and a propagator's own state
   may be left mid-run: nothing runs again, the search is ending.

   THE SITES (D-0278 section 2): the 1UIP walk per resolution step ([Analysis]), alldiff's
   matching once per pass, a table's position, a regular layer, a cumulative task,
   element's interior walk and its lazy hole reasons ([Element.hole_facts], per hole: a
   reason forced inside a propagator's run or when a trace or the walk first reads it,
   before any of its lines). The trace and PB conflict analysis ask the search's stop
   themselves (per trail entry, per elimination, D-0149), the engine every 128 runs.
   Since D-0299 (M11-complexity-T19), inside one trace entry too: [Justify] before each
   node it writes (between the lines of a derivation), the trace before each line of an
   entry and per fact a settle deduplicates, PB analysis per literal it looks up and
   [Ladder.lift] per term of its fold. A stop between two lines leaves every written line
   whole, and the poll disarms itself when it raises (below).
   Since D-0305 (M11-complexity-T20), two more, each where a gap between two asks was
   measured: [Engine.row_of] once the instance's row is built, weighted by its terms (PB
   analysis has written nothing then), and the closure's walk
   ([Analysis.dependency_levels]) per fact it locates, through the [scope_of] that
   [Learn.at_conflict] hands it. What a poll cannot cut is one collection of the major
   heap forced by the heap budget ([Encoding.heap_overrun], about 2 s at 8 GiB), which
   D-0299 had read as a gap inside element's reasons.

   WHAT A [Stop] PRODUCES. [Engine.propagate] lets it through after clearing its queue (its
   handler for any exception), and [Search] turns it into [Limit_hit] where it lands: the
   same `limit: reached` line as a stop between two runs (`at=propagation`, or
   `at=analysis` from the 1UIP walk), the incumbent printed, NO CONCLUSION, and the proof
   ended by [Search.conclude_stopped]. Without --time-limit the stop asked reads no clock,
   only whether a stop signal came (SIGTERM, SIGINT, SIGXCPU: the search's own stop asks
   the same), so a run without a limit and without a signal is the same bytes; outside the
   search [poll_armed] is [None] (the compile, the tests). [poll] is then a subtraction, a
   comparison and, every [poll_every] units, a reset.

   GRANULARITY. [poll_every] = 4096 units. The 1UIP walk polls 256 per resolution step (a
   clock read every 16 steps); a propagator polls once per pass, or once per position or
   layer, weighted by the values, tuples or edges it is about to scan, so a clock read
   bounds a few milliseconds of work at most, and one read (Unix.gettimeofday, a vDSO call)
   costs about 30 ns. A poll per fact of the walk, or per variable of alldiff's matching,
   measured 0.06 % and 0.3 % of instructions; at this granularity handball12 and costas13
   pay 0.03 % and 0.05 % (D-0278 section 3, with the tolerance). *)

exception Stop

(* The search's stop as asked inside a step: [Some f] from the search's start to its end
   (bin/main.ml), [None] otherwise. *)
let poll_armed : (unit -> bool) option ref = ref None

(* Units between two asks. A ref only for the test knob of bin/main.ml
   (BAGUETTE_TEST_POLL=K, which asks at every unit and fakes a passed limit at the K-th ask)
   and test_endtoend.ml. *)
let poll_every = ref 4096
let poll_left = ref 4096

(* ONE-SHOT (D-0299): the poll that raises [Stop] disarms itself first. Since D-0299 a
   [Justify] derivation polls between its lines, and what runs after a stop -- the
   stopped run's own proof ending (deletions, the conclusion), a probe's census -- must
   not be stopped again half way by a poll that still says yes. *)
let poll_check () =
  poll_left := !poll_every;
  match !poll_armed with
  | Some f when f () ->
      poll_armed := None;
      raise Stop
  | _ -> ()

let poll w =
  poll_left := !poll_left - w;
  if !poll_left < 0 then poll_check ()
