# baguette

A constraint programming solver with VeriPB proof logging and higher-order explanations.

- **Input**: FlatZinc (a subset — see `docs/SPEC.md`)
- **Output**: solutions + a VeriPB **3.0** proof that the checker accepts. 3.0 is the
  only format the solver emits (D-0046 removed 2.0, the `BAGUETTE_PROOF_FORMAT` switch
  and the second checker)
- **Language**: OCaml 5, built with dune

---

## Context budget — read this before you open a file

`docs/` is **3.8 MB ≈ 950k tokens** and `WORKLOG.md` alone is ~885 KB ≈ 220k tokens (measured
2026-11-30; `du -sh docs; wc -c WORKLOG.md docs/*.md` re-measures, and the sizes below grow
with every wave). Reading them "to be thorough" costs more than the work you were dispatched
to do, and a session that spends its context on reading has none left for the task. So the
rule is:

**Never read a file over ~20 KB whole. Scope the read.**

| File | Size | How to read it |
|---|---|---|
| `WORKLOG.md` | ~885 KB | **The `SessionStart` hook already printed `## Active claims` for you.** Do not re-read the file to get it. For other sections: `sed -n '/^## Cross-session requests/,/^## Completed/p' WORKLOG.md`, or `tail -60` for the latest handoff notes. |
| `docs/DECISIONS.md` | 3.0 MB | Never whole. `grep -n 'D-0028' docs/DECISIONS.md` then `sed -n '<start>,<end>p'`. To catch up: `grep -n '^## D-' docs/DECISIONS.md \| tail -20`. |
| `docs/ROADMAP.md` | ~440 KB | Never whole. `grep -n -A8 'M1-T31' docs/ROADMAP.md` for your task's row. |
| `docs/PROOF-FORMAT.md` | 90 KB | By section, and the sections are stable: §1 the checker, §2 **historical** (the 2.0 grammar D-0046 removed — do not read it for the contract), §2a **the contract**: the 3.0 rules, the `pol` operators and the traps, §3 encoding (normative), §4 per-propagator justification, §5 backtracking/deletion, §6 debugging a rejected proof. Find §4 with `grep -n '^## 4\.' docs/PROOF-FORMAT.md` rather than a pinned line range. |
| `docs/GCS-COMPARISON.md` | 29 KB | Background. Read only if the task is explicitly about the comparison. |
| `docs/SPEC.md` | 43 KB | Normative. Read the relevant section whole; §2.1 is the FlatZinc subset, §3.2 consistency levels, §3.3 explanations. |
| `docs/INVARIANTS.md` | 23 KB | Read whole before touching `lib/core/`. |
| `docs/ARCHITECTURE.md` | 35 KB | Read whole if you are changing structure. Its §1 module map is the same text as the map below (**re-verified against the tree on 2026-11-30**). |
| `docs/GLOSSARY.md` | 10 KB | Read whole if the vocabulary is new to you. |
| `docs/EXPLANATION-REVIEW.md` | 11 KB | A report of 2026-09-18 comparing the explanation mechanism with the literature. Background only. |
| `docs/REFERENCES.md` | 55 KB | One line per `D-`, `M` and `I-` reference the code cites. `grep -n 'D-0216' docs/REFERENCES.md` before opening DECISIONS.md. |

**Module headers are the cheapest documentation in this repo.** Every module in `lib/`
opens with a comment stating what it is, its consistency level, and which spec section
governs it. `head -40 lib/core/prop/linear.ml` answers most questions about a propagator
for ~400 tokens. Do that before grepping, and grep before reading whole files.

**Command output is context too.** `dune runtest`, `make bench` and model runs emit far
more than you need:

```sh
(ulimit -v 4000000; timeout 900 make test) > /tmp/test-$$.log 2>&1; tail -40 /tmp/test-$$.log
grep -c FAIL /tmp/test-$$.log
```

Never pipe a full test or benchmark run into your context and then read it. Redirect,
then `grep`/`tail`. Report the peak RSS line and the failures, not the transcript.

---

## Read before you start

This project is worked on by **several Claude sessions at once, in this same checkout,
on the same branch**. The protocol below is not optional; ignoring it means two sessions
overwrite each other's work.

### The protocol

1. **Know what is claimed.** The `SessionStart` hook prints `## Active claims` from
   `WORKLOG.md` at the top of your session. That is your copy — work from it. Re-read
   from disk only if you have reason to think it changed under you (a long session, or a
   `git pull`), and then re-read *that section*, not the file.
2. **Claim before you edit.** Append your task to the `## Active claims` table in
   `WORKLOG.md` with a task ID from `docs/ROADMAP.md`, the files you intend to touch,
   and a session tag. Commit that claim immediately, before writing any code.
3. **Do not touch files claimed by another session.** If you need a change in a claimed
   file, write the request under `## Cross-session requests` in `WORKLOG.md` and work on
   something else. Do not wait.
4. **Release when done.** Move your row to `## Completed`, and write two or three lines
   under `## Handoff notes` saying what changed and what the next session should know.
5. **Commit in small pieces.** A session that runs for an hour without committing is a
   session whose work another session will clobber.

`/claim`, `/handoff` and `/check` automate steps 2, 4 and the pre-commit gate.

### dune's build directory is shared, and it is locked

`dune` takes a **global lock on `_build/`**. Two sessions running `dune build` in this
checkout at the same time will corrupt `_build/.lock` and both will fail with
*"Unexpected contents of build directory global lock file"*.

File-level claims do not protect you from this. Either build when no one else is, or
build into your own directory:

```sh
dune build --build-dir=/tmp/baguette-build-$$ lib/core/
```

If you find `_build/.lock` already corrupted, check whether another session is mid-build
before deleting it — deleting it under a running build breaks that build.

Scope your builds to your own directory (`dune build lib/core/`) rather than a bare
`dune build`, which will also try to compile whatever half-finished state the other
sessions have on disk and fail for reasons that are not yours.

### If you are working in a worktree under `.claude/worktrees/`

`make` and a bare `dune build` **do not work from there**, and the error does not say why:

```
Error: Don't know about directory .claude/worktrees/<name> specified on the command line!
Error: No rule found for alias .claude/worktrees/<name>/default
```

The cause is that the worktree lives *inside* the main checkout, so dune walks up, finds
the outer `dune-project` first, and treats your worktree as a subdirectory of the outer
project rather than as a project of its own.

Pass `--root .` to pin the project root to the worktree. That also puts `_build` inside
the worktree, which is what you want anyway — it is then a private build directory, so
the shared `_build/.lock` above stops being your problem:

```sh
dune build   --root .
dune runtest --root .
```

Do **not** reach for a `--build-dir` outside the checkout instead. Two suites locate
`test/models/` and `test/expected/` relative to the cwd or the executable, and the
mutation harness needs `scripts/mutate_proof.sh`; from an out-of-tree build directory
they cannot find those. They say so rather than passing quietly, which is the behaviour
to preserve:

```
FAIL scripts/mutate_proof.sh was not found ... NOT ONE mutation lane ran. This is not a pass.
```

`BAGUETTE_ROOT=<checkout>` fixes the mutation harness but not the other two; `--root .`
fixes all three.

### A script run directly does not build the solver, so it can pass on a stale one

`dune runtest --root .` now builds `bin/main.exe` as well (`test/unit/dune` depends on it since
M9-no-proof-T2). A script run on its own does not. So this sequence, after an edit, silently
tests the solver you had before your change:

```sh
dune build --root . lib/       # the library changed, the binary was not rebuilt
./scripts/run_model_tests.sh   # green -- against the OLD main.exe
```

`make models` depends on `build`, so `make` is safe — but `make` does not work in a
worktree, which is exactly where everyone runs the script directly. Found twice on
2026-09-17: once by the M2-T7 session, whose deliberately-broken attribution looked green
at 34/34 until it ran `dune build --root . bin/`, and once by the orchestrator, who
compared proof artefacts "before and after" a merge and got a byte-identical answer
because the `dune` call had failed and both runs used the same binary.

**And `dune runtest` without `--force` re-runs only what dune thinks changed**, so its
check count can be far *lower* than the suite's and still say `0 FAIL`. On 2026-09-17 a
session reported "938 ok" from a plain `dune runtest` against a suite of 1576 — no
failures, but two thirds of the checks simply had not been re-run, and the low number
went unremarked because nothing about it looks like an error. Always `--force` when you
are reporting a count:

```sh
(ulimit -v 4000000; timeout 1800 dune runtest --root . --force)
```

**Build the binary explicitly before any run that uses it**, and check that the build
actually succeeded rather than trusting that the line scrolled past:

```sh
dune build --root . bin/ && ./scripts/run_model_tests.sh
```

A comparison whose two sides used the same binary is not evidence of no change; it is no
evidence at all. If you are measuring a before/after, hash the binary too.

### Files that are contention hotspots

Edits to these are frequent conflicts. Claim them explicitly and keep the edit short:

| File | Why |
|---|---|
| `lib/core/dune`, `lib/*/dune` | every new module adds a line |
| `docs/ROADMAP.md` | task status |
| `WORKLOG.md` | by design — append only, never rewrite others' rows |
| `lib/core/explanation.ml` | central ADT, every propagator depends on it |

Append-only discipline on `WORKLOG.md` and `docs/DECISIONS.md`: add at the bottom of the
relevant section, never reflow or reorder what is already there. That makes git's merge
of concurrent edits succeed instead of conflicting.

---

## Where things are

Dependency direction is strictly `flatzinc -> core -> proof`. `core` must not depend on
`flatzinc`. `proof` must not reach back into `core`'s mutable state — it receives values.

This map is current, and since 2026-09-18 `docs/ARCHITECTURE.md` §1 says the same thing —
it had drifted for months, listing three propagators that never existed (`alldiff`,
`element`, `clause`) and omitting eleven that do. **The two are now duplicates, so they can
drift again: if you add or move a module, change both.** This copy exists because it is the
one you already have in context; §1 exists because it is where someone changing the
structure looks.

```
bin/main.ml                 CLI: parse args, wire everything, print results

lib/flatzinc/   Baguette_flatzinc
  pos.ml error.ml           source positions; the single front-end error type
  ast.ml                    FlatZinc syntax tree, restricted to SPEC 2.1
  lexer.ml parser.ml        hand-written scanner + recursive descent (D-0006)
  model.ml                  the front end's output: vars, domains, constraints
  builder.ml                ast -> Model.t, and the normative rules of SPEC 2.1; one
                            function per builtin family over a [ctx] (D-0291)
  arith_aux.ml              the arithmetic family's sign and ladder Booleans, shared by
                            builder.ml and lib/scp/reader.ml (M23-inputs-T4, D-0230)
  compile.ml                Model.t -> store + PB encoding + propagator instances;
                            this is the flatzinc -> core edge. One [post_*] function per
                            constraint family over a [ctx] record (D-0291). [rung_scope]
                            is the ONE rule that says which reifications take the rung
                            form (D-0314). [rewrite_elements], run by bin/main.ml before
                            [compile], gives an element result held by its element alone
                            a scaled auxiliary (x = v0 + g y, y over 0..W), so x leaves the
                            order encoding: BAGUETTE_ELEMENT_SCALE, on by default since
                            D-0394 (D-0392)
  output.ml                 solution printing in FlatZinc output format

lib/scp/        Baguette_scp (M23-inputs, D-0228 section 14, D-0230)
  sexp.ml                   .scp text -> s-expressions with positions: iterative, linear,
                            through a 64 KiB buffer, one item's tree alive at a time
  reader.ml                 .scp (cake_pb_cp's grammar, version 1) -> the same Model.t
                            builder.ml produces; refuses with a position what baguette
                            does not propagate. Depends on lib/flatzinc for Model

lib/core/       Baguette_core
  var.ml                    variable identity (abstract int)
  domain.ml                 bounds pair + lazily allocated hole set, a VERSION of a
                            per-variable hole log since D-0222 (ARCH §2)
  store.ml store.mli        backtrackable store: domains + undo trail (ARCH §3). The
                            bulk mutator [remove_interior] removes a run of interior values
                            in ONE trail entry, one trace line per removed gap (D-0268,
                            D-0269)
  reason.ml                 WHICH FACTS justify a pruning, as declarative data, and
                            [justified], the one value a mutator takes (D-0026)
  explanation.ml    *****   THE Explanation ADT: HOW the checker is convinced, as a
                            cutting-planes expression over model rows and facts
                            (D-0026, M2-T8). Read SPEC §3.3 + ARCH §4 first. Check
                            `## Active claims` before touching this file. No new
                            constructor without a decision record. explanation.mli makes [t]
                            private: only the smart constructors build it (D-0293)
  justify.ml justify.mli    Explanation.t -> VeriPB rules -> constraint id. Lives in
                            core, not proof, because proof cannot see Explanation. Its
                            claim index is keyed by the clause's fingerprint, the trace-
                            line pool's key (D-0393)
  rup_hints.ml              the lines a `rup` rests on, found by simulating the checker's
                            hinted check over lines whose content the solver keeps (a
                            trace line's clause, a Linear row's terms, a learned row), the
                            ladder, the links between minted atoms and level-0 unit lines,
                            so the line is written with them as its hint list
                            (BAGUETTE_HINTS=learned,reason,trace; off by default, D-0397)
  trace.ml                  records what a branch learned so its nogood is plain RUP
                            (D-0018, M1-T13).
                            BAGUETTE_TRACE_POL=1 writes a linear pruning as pol + ia, off
                            by default (D-0311). A line settled past holes after the bits
                            arm's `ia` is a HINTED `rup` (the hole lines, ladder rows or a
                            level-0 ladder lemma, the `ia`), BAGUETTE_SETTLE_HINT=0 the
                            unhinted one; on by default since D-0393
  learned.ml                the LEARNED-CONSTRAINT type: a PB inequality of which a
                            clause is the degree-1 case, plus its runtime instance and
                            its proof-side introduction/deletion (M2-L1, D-0044)
  learn.ml                  1UIP clause learning over order literals, its semantic
                            minimisation, its `rup` derivation and the backjump it
                            licenses (M2-L3). Removing root-level and re-derivable
                            literals from the learned clause is BAGUETTE_MINIMISE
                            (off, root, local, rec), `rec` by default since D-0349
                            (`off` before, D-0241). BAGUETTE_BUMP=cut bumps the
                            clause as cut, before minimisation (default `learned`,
                            the minimised clause; D-0354)
  analysis.ml               the implication graph and the cut, AS DATA. The criterion
                            is a swappable record carrying its own postcondition
                            (M2-L2)
  reduce.ml                 REDUCTION as a named, swappable component: `division` and
                            `roundToOne`, the pluggable field being outcome.derive
                            (M2-L5)
  pb_analysis.ml            PB conflict analysis: eliminate the pivot by linear
                            combination + reduction, clause path as fallback. Stops on
                            SLACK, never on counting conflict-level literals -- see the
                            header, and do not "optimise" that back (M2-L6). Every
                            conflict is analysed by default; BAGUETTE_PB_GATE=auto skips
                            analyses once fewer than three in four of those that read a row
                            give a row saying more than a clause, never all (one in 65),
                            with a budget of 2 000 terms an analysis (off by default,
                            M19-config-T21, D-0315). Under the free search's CDCL loop it
                            is the single analysis (BAGUETTE_PB_ONLY), gives up on a row of
                            more than 50 terms (BAGUETTE_PB_MAX_TERMS), D-0367, and in place
                            of a row that is a clause learns the clause loop's minimised
                            1UIP clause, bumping its variables (BAGUETTE_PB_CLAUSE=loop,
                            D-0371; `rowclause` before). Its per-variable mover cache
                            (`Vread`) holds no trail entry between two analyses (D-0394)
  ladder.ml                 the order-encoding ladder chain AS A ROW, so a PB reason
                            can propagate: lifts a Linear reason onto the ladder rungs
                            that actually carry its strength (M2-L11, D-0028/D-0010)
  retention.ml              the learned-constraint DATABASE, and the SINGLE owner of a
                            learned constraint's lifetime, its proof id AND its engine
                            instance (an eviction removes both, D-0226). Policies are
                            swappable (`keep_all`, `fifo`, `lbd`, `tiered`) and the default
                            is `tiered` BY MEASUREMENT since D-0226 (`keep_all` before:
                            D-0051, D-0221) (M2-L4)
  view.ml                   VIEWS (+-x + k) and constants-as-variables, as a RENDERING
                            onto the base's order literals -- no PB variables of its
                            own, no name, so no sanitize table (M4-T0, D-0058)
  propagator.ml             the PROPAGATOR module type (300 lines — read it whole)
  engine.ml                 propagate-to-fixpoint loop and the queue (ARCH §5). The
                            queue is FIFO; BAGUETTE_PRIORITY=classes runs cheap
                            propagators first (four cost classes), off by default
                            (D-0246). BAGUETTE_DIAG=1 prints its counters, and learn.ml's,
                            at exit (D-0283)
  search.ml                 DFS, branching, backtracking, every step proof-logged.
                            Restarts are the DEFAULT since D-0261 (SPEC 3.4: the free
                            search, `--fixed-search` for the annotation alone): NRestart t
                            unwinds to level t and re-enters that node, no new proof rule.
                            The CDCL loop `Search.cdcl` beside `dfs` (D-0219) is the FREE
                            search's default since D-0330: after a conflict the search
                            jumps back to the learned clause's asserting level; `--no-cdcl`
                            (BAGUETTE_CDCL=0) and `--fixed-search` keep `dfs`. On that
                            loop every conflict goes to ONE PB analysis over every reason,
                            its row the only learned constraint and a clause its degree-1
                            case (`C'`, D-0328 to D-0358), the DEFAULT since D-0367:
                            [free_search_pb_defaults] sets the seven BAGUETTE_PB_* switches
                            the environment leaves unset; `--no-cdcl` and `--fixed-search`
                            keep the clause loop with PB rows beside. Behind switches, off:
                            BAGUETTE_JUMP_REUSE (keep the levels the order would redo,
                            D-0329), `--chrono T` (D-0224)
  restart.ml                WHEN to restart: Luby, geometric, Glucose's LBD average
                            (with a Luby floor), the stable alternation (M10-T2)
  phase.ml                  phase saving: the value a variable was last fixed at,
                            read when its level is undone (M10-T2, D-0137).
                            BAGUETTE_PHASE_VARS=unannotated|activity-runs keeps the
                            annotation's value choice, off by default (D-0309)
  activity.ml               the activity heuristic: VSIDS score per variable,
                            learned-clause bumps, EVSIDS decay (M10-T3, D-0137).
                            BAGUETTE_ACTIVITY_VARS=search restricts its runs to the
                            annotation's variables, off by default (D-0309)
  guide.ml                  the INCUMBENT as a search guide in an optimisation, under the
                            free search: its value first (BAGUETTE_OPT=phase), and LNS
                            neighbourhoods between restarts (lns), ended by a restart; no
                            proof rule. lns2 draws the prefix from the search annotation's
                            variables, 30 conflicts a neighbourhood; lns3 opens them only once
                            the free search stalls, with a decaying share. On the loop the
                            prefix is decided again after a jump into it and a neighbourhood is
                            exhausted when one of its literals is false (BAGUETTE_LNS_REPLACE).
                            lns3 with that walk is the DEFAULT since D-0320 (lns2 since D-0312
                            before), `off` the search without the guide; BAGUETTE_DIAG=1 says
                            how neighbourhoods end (M19-config-T7, D-0303, D-0307, D-0320)
  probe.ml                  PROBING at the root (failed literals): each bound literal of a
                            small domain pushed on level 1 and propagated; a failure is a
                            failed one-decision node, its nogood filed at level 0 and its
                            negation asserted there. BAGUETTE_PROBE=off|root, default off,
                            budget in propagator runs (M19-config-T8, D-0250)
  checked.ml                checked integer arithmetic + the overflow cap (M1-T23)
  interval.ml               interval arithmetic: mul, square, div of bounds (M4-T4a)
  debug.ml                  BAGUETTE_DEBUG-gated invariant checks
  oracle.ml                 the CONSISTENCY ORACLE (BAGUETTE_CONSISTENCY, M2-T10): does a
                            propagator at a fixpoint prune as strongly as its declared
                            level; brute force, moved out of engine.ml (M22-review-T9, D-0296)
  counters.ml               the core's COUNTERS for the reports and the tests, one record
                            [Counters.c] with one [reset] (M22-review-T11, D-0297); the
                            engine's run and wake counters stay refs of engine.ml (hot path)
  prop/                     one module per constraint family:
    pb.ml                   the LEARNED PB ROW AS A PROPAGATOR: counter/slack over
                            Lit.t, reading LIVE domains and the order ladder. The
                            solving-side object of D-0054; D-0055 spends D-0044's
                            "no new propagator family" bet knowingly (M2-L13). Under the
                            free search's CDCL loop the rows COUNT (BAGUETTE_PB_WAKE=count,
                            with the open test and RoundingSat's hybrid, D-0346, D-0353),
                            and a row over 50 terms is kept but not propagated
                            (BAGUETTE_PB_PROPAGATE_MAX in learned.ml, the 50 chosen on 26
                            held-out instances without proof, D-0352), D-0367
    arith.ml                int_times / int_div / int_abs. The CASE SPLIT LIVES IN THE
                            MODEL: guarded linear rows over M3-reified Booleans, so every
                            pruning is Linear's and no Explanation constructor was needed
                            (M4-T4b, D-0060). BAGUETTE_ARITH_SPLIT=bits splits on the case
                            variable's bits instead of its values (default `values`, D-0276)
    alldiff.ml              all_different_int, DOMAIN consistent, two stages: Hall
                            intervals on the bounds with the multi-row Hall justification
                            (M4-T1, D-0061), then a maximum matching that prunes values
                            (M4-T2), skipped when it cannot prune (D-0215). Its .opb
                            rows: one per VALUE for every scope by default since D-0385
                            (BAGUETTE_ALLDIFF_ROWS=amo); pairwise under `pairs` and `--e2e`,
                            and under `auto` up to 16 000 000 rows a scope (D-0272 amendment)
    gcc.ml                  global_cardinality by interval CAPACITY -- alldiff generalised;
                            counting rows over the ORDER encoding (M7-T16, D-0078)
    element.ml              array_int_element over a constant array, DOMAIN consistent.
                            The index is a VIEW, not an auxiliary (D-0058), and the
                            pruning is an interior hole in its own domain (M4-T3), a
                            run of them one [Store.remove_interior] (D-0268)
    maxmin.ml               array_int_maximum / array_int_minimum (and int_max/int_min as
                            the two-element case), BOUNDS consistent over one clause row per
                            value; minimum is maximum over negated views (M4-T9, D-0095).
                            Over bits: one SELECTOR row per operand + a clause, each
                            pruning one Resolve `pol` (M8-bits-encoding-T3, D-0134)
    cumulative.ml           cumulative (and disjunctive as cap 1, r 1): time-table filtering
                            over gcc's window indicators, one capacity row per time point,
                            CHECKING; the first Needs_derivation family whose CONFLICTS carry
                            facts, so they can be learned from (M4-T10, D-0096). Also diffn's
                            two RELAXATIONS: mznlib/fzn_diffn.mzn keeps std's pairs and adds
                            cumulative over order copies of x and of y (no module of its
                            own; the capacity rows are model rows, M18-coverage-T2, D-0213)
                            [pb_row]: a push or an overload hands PB conflict analysis its
                            capacity row with the tasks it does not lean on cleared
                            (BAGUETTE_CUMULATIVE_ROW=cleared|raw|off|auto, D-0321; auto by
                            default: the row reaches BAGUETTE_PB_ONLY's analysis only)
    cumulative_energy.ml    THE PROPAGATOR THE SOLVER RUNS for cumulative: cumulative.ml's
                            time-table, then the energy rules over a WINDOW (overload
                            checking, time-table edge-finding), CHECKING;
                            BAGUETTE_CUMULATIVE=tt|overload|ef, ef by default (D-0322 s6). One derivation: the sum of the window's
                            capacity rows, each task's leftover literals resolved into guards
                            by ladder chains and literal axioms, under the negated conclusion
                            for a push; the propagator acts on that sum's own arithmetic
                            (M25-gap-T3, D-0322)
    cumulative_detect.ml    WHICH windows the energy rules try: the quadratic scan of D-0322,
                            or a Theta-tree (the profile and the supply folded into B(t), gray
                            tasks for edge-finding) that names the SAME windows in the same
                            order; BAGUETTE_CUMULATIVE_DETECT=scan|tree|auto|check, auto
                            (the tree from 40 tasks) by default (D-0340)
    regular.ml              regular (DFA) through mznlib's baguette_regular, DOMAIN
                            consistent over the letters and (n+1)*Q STATE FLAGS (store
                            variables, so a dead state is a trail entry); every pruning one
                            rup against its rows plus the backward-chain lemmas
                            Encoding.start_proof derives (M7-T28, D-0146). The reasons name
                            the LETTERS only, recursing into the dead flags' own tails (D-0151)
    inverse.ml              inverse(f, g) through mznlib's baguette_inverse: CHANNEL filtering
                            (j in f_i <=> i in g_j), CHECKING, every pruning one rup; compile.ml
                            adds all_different over each array whose pairwise rows are cited
                            ROOT LEMMAS (Encoding.add_cited_lemma) (M7-T28, D-0151)
    member.ml               member(x, y) through mznlib's baguette_member: DOMAIN consistent
                            over x, y and one SELECTOR per position (store variables, as
                            regular's flags), b_k -> x_k = y as six rows at most; a line that
                            walks a hole rests on threshold lemmas written AHEAD, and a value
                            of y two holes exclude on a derivation ahead (M7-T28, D-0159,
                            D-0170)
    table.ml                table(x, T) through mznlib's baguette_table: DOMAIN consistent over
                            x and one SELECTOR per tuple (store variables, as member's), one
                            DEF row s_t -> x = t per tuple; every pruning one rup with its
                            reasons on the letters (M18-coverage-T1, D-0206)
    circuit.ml              circuit through mznlib's baguette_circuit, beside all_different:
                            CHECKING plus Chuffed's PREVENT over MTZ POSITION store variables
                            (succ_u = v -> pos_v = pos_u + 1 in the .opb, the definition); a
                            subtour cut is ONE pol, the rows around the cycle divided by n,
                            written ahead (M18-coverage-T3, D-0217)
    linear.ml               int_lin_le. THE REFERENCE PROPAGATOR — copy this shape.
                            A row with a bits term snapshots its terms WITHOUT the
                            derivations their bounds rest on, which only the order
                            rendering reads (BAGUETTE_CITES=read, the default since
                            D-0390; `all` builds them; the same bytes either way)
    lin_eq.ml               int_lin_eq (two model rows, see D-0011)
    ne.ml                   int_lin_ne and int_ne (VALUE consistency)
    int_le.ml int_lt.ml     degenerate linear constraints, delegate to Linear
    int_eq.ml               delegates to Lin_eq
    bool2int.ml             bool <-> int channelling
    clause.ml               clauses over ORDER literals (Bounds); the degree-1 face of
                            pb.ml, plus the bool_clause/array_bool_or/and/eq/not
                            family as Domain submodules (M2-L12)
    reif.ml                 the REIFICATION DISPATCHER: author supplies enforce-hold /
                            enforce-not-hold / entailment; framework does the collapse,
                            the contrapositive and the polarity (M3-T4, D-0057). Also the
                            RUNG PIECE the two authors share: a guarded bound of one order
                            variable as a two-literal clause, doing what Linear does on
                            the big-M row it replaces (D-0314)
    reif_lin_le.ml          b <-> (sum a x <= c) as two big-M int_lin_le rows; over ONE order
                            variable and a constant, as two CLAUSES over the rung of the
                            comparison, propagated by reif.ml's rung pieces with Linear's
                            prunings and reasons, each pruning one rup (the rung form,
                            D-0314; BAGUETTE_REIF_ROWS=bigm|clauses)
    reif_lin_eq.ml          int_eq_reif / int_ne_reif, one arg apart (D-0057); the rung form
                            is three clauses over two rungs and no selector (D-0314)
    order_reason.ml         bound-fact chains in the order encoding (D-0010)

lib/proof/      Baguette_proof
  lit.ml                    encoding literals; naming is NORMATIVE (PROOF-FORMAT §3)
  encoding.ml encoding.mli  which variable has which encoding; channelling. BITS for
                            every eligible variable of width 2 or more by default
                            (`--bits-above 0`, D-0201), `--bits-above none` the order
                            encoding everywhere. The heap budget's refusal reads resident
                            memory (D-0278), and only when the address space is nearly spent too (D-0308)
  opb.ml                    writes the .opb model file; under --proof-comments the .opb
                            also carries `*` reader comments (D-0290)
  writer.ml writer.mli      writes the .pbp proof; owns the constraint-id counter
                            (I-X2: an id you receive is an id you must delete). A SAT
                            answer's proof is cut back to its header and `sol` at the
                            conclusion (D-0313; BAGUETTE_SAT_PROOF=full keeps every line).
                            A trace line a backjump deletes stays DORMANT in the checker's
                            database and is cited again when its clause comes back, at most
                            min(300 000, max(1 000, 0.5 x the model's rows)) of them, on by
                            default since D-0387 (D-0386; BAGUETTE_TRACE_REUSE=0 is off)
  text.ml                   one line's bytes, for writer.ml and opb.ml: integers and
                            literal names written in place, each variable's name prefix
                            rendered once (M20-pernode-T5, D-0209)
  e2e.ml                    the END-TO-END PREFIX under --e2e: derives each of baguette's
                            rows from cake_pb_cp's verified .opb; nothing in it is
                            trusted, every line is checked (M14-T3, D-0187)
  name_tbl.ml               the table keyed by a FlatZinc identifier: String.equal and
                            String.hash (Hashtbl.hash's value without its dispatch), for
                            Encoding, Justify and Store's name index (M20-pernode-T4, D-0236)
  checker.ml                resolves which veripb to use; mirrors scripts/checker.sh
  deadline.ml               --time-limit BEFORE the search: the parse, compile, .opb and
                            start_proof tick a weight, one clock read per 2^20 units, at the
                            limit plus 1 s (D-0263); and [poll], the stop asked INSIDE one
                            long search step that writes no proof: the 1UIP walk, a
                            propagator's own loop (D-0278)

test/unit/                  25 binaries: test_core test_domain test_engine test_prop
                            test_proof test_justify test_trace test_flatzinc
                            test_compile test_endtoend test_matrix test_mutation
                            test_output test_random test_interval test_learned
                            test_learn test_analysis test_ladder test_retention test_clause test_pb test_consistency
                            test_search_strategy (M10: restarts, phases, activity)
                            test_scp (M23-inputs: the .scp reader)
  mem_guard.ml              NOT a test binary: the shared Gc-alarm heap guard every
                            suite installs (M1-T53). All 25 announce arming under
                            BAGUETTE_TEST_HEAP_CAP_ANNOUNCE=1
  domain_helper.ml          NOT a test binary: Domain.of_list and change_of, test-only
                            constructors moved out of lib/ (M22-review-T5, D-0248)
  mutation.ml               NOT a test binary: the typed proof corruptions (Mutation.make,
                            create_mutated, fired) the mutation lanes apply through the
                            writer's one hook, moved out of writer.ml (M22-review-T9, D-0296)
test/models/                311 .fzn models  test/expected/  their expected outputs
test/scp/                   25 .scp models   test/scp/expected/  theirs (M23-inputs, D-0230)
mznlib/                     baguette's MiniZinc library: the fzn_*.mzn redefinitions that
                            route a global to a native propagator or to its decomposition
scripts/                    checker.sh verify_proof.sh run_model_tests.sh shrink.sh
                            mutate_proof.sh check_test_widths.py check_fmt.sh
                            check_determinism.sh check_unlimited.sh bootstrap.sh; the lanes
                            (diff, scaling, e2e, sym, fuzz, factor)_lane.sh;
                            free_model_tests.sh and fzn_fix_solution.py (`make
                            models-free`); compare_run.sh and
                            corpus_run.sh (Challenge and corpus runs) with their
                            *_selftest.sh; run_scp_tests.sh (the .scp models, `make scp`).
                            scripts/README.md is the operating manual for the node
tools/                      baguette.msc (the MiniZinc solver configuration); compare/
                            (Challenge scoring, the README's performance table); e2e/
                            (the cake_pb_cp end-to-end chain); symmetry/ (dejavu,
                            `make sym`); fuzz/; lp/ (opb2lp.py)
tools/scp/                  the .scp lanes: validate.py (an answer against the .scp alone),
                            fzn_lane.sh, random_lane.py, mutate.sh (D-0230)
bench/                      measurement harnesses and their results; bench/challenge/ and
                            bench/series/ hold the Challenge runs (README.md in each)
```

## Commands

```sh
make build          # dune build
make test           # unit + model + proof-checking tests
make check          # fmt-check + build + lint + determinism + unlimit + selftests
                    # + test — the gate.
                    # It VERIFIES formatting and no longer fixes it (M1-T64): an
                    # unformatted file fails the gate instead of being silently
                    # rewritten in your working tree.
make fmt            # the explicit fixer. Rewrites files. Run it, then stage only YOURS
make release        # optimised binary in _build_release/default/bin/main.exe
make proof FZN=test/models/foo.fzn   # solve and verify one model's proof
make bench ARGS="..."                # measurement only, never a commit gate
make diff ARGS="--tier all -j 16"    # the DIFFERENTIAL lane (M11-T2, D-0141): real instances at a
                                     # fixed node budget, stdout + counters + proof hashes against
                                     # bench/diff/reference; add --debug for the BAGUETTE_DEBUG pass.
                                     # Node only. Re-record (--update) only after a gated merge that
                                     # changes the search on purpose, in its own commit
make scaling ARGS="-j 16"            # the SCALING lane, a GATE since M11-complexity-T6 (D-0160): fails
                                     # when late - early instructions per node grows past the ratcheted
                                     # baseline by 0.5 % of the late cost; the ratio is information only
```

---

## Dispatching subagents

If you are an orchestrator session, the sub-sessions you spawn are the largest single
line in this project's token bill, because each one starts with no context and
rediscovers the codebase from scratch. Four rules:

1. **Give the agent its coordinates, not a search.** Name the files, the module headers
   to read, and the doc sections by line range. "Fix the `pol` step in
   `lib/core/prop/linear.ml:317,352`, see `justify.ml:288`, PROOF-FORMAT §4" costs a
   fraction of "investigate the linear propagator's justification".
2. **Match the effort to the task.** Design, proof-soundness and conflict-analysis work
   earn `high`/`xhigh`. Mechanical work — adding a test model, widening a comment to
   name both checker wordings, formatting, running the gate and reporting — does not.
   Dispatch those at `low` or `medium`.
3. **Match the model tier to the task.** Reading-and-reporting work (locate every site
   that matches a string; summarise what a suite failed on) does not need the top tier.
   Reserve it for the work where the explanation type or the proof is at stake.
4. **Bound the report.** Say what you want back and what you do not: *"Return the file
   and line of each site, one line of context each, and the final `make check` verdict.
   Do not paste source or test output."* An unbounded agent report lands in your context
   and is re-read on every subsequent turn of your session.

**Reserve each agent's decision-record number when you launch it** ("Your record is D-0XXX, use no
other"). "The first free number above main's" collides when agents run in parallel: on 2026-11-20 two
pairs of branches both took D-0169 and D-0170 and had to be renumbered at merge, in every file that
cited them.

Use `Explore`-style read-only agents for "where is X" questions and reserve
general-purpose agents for work that actually edits. Continue an existing agent rather
than spawning a fresh one for a follow-up in the same area — the fresh one pays the
discovery cost again.

### Orchestrating: what the user expects

Recorded from the user's own words, November 2026. Each rule names when it does not apply.

- **Keep the node busy.** While agents run, start every task whose files nobody holds (claim
  first) and queue the rest until the holder merges ("on lance encore plus de travail en
  parallèle", 2026-11-18). Not when the node is loaded by the user's own experiments.
- **Never stop an agent mid-task** to free a file or to save time ("ne coupons pas les agents en
  route, ça pourrait désorganiser la progression et on pourrait oublier des trucs"). The
  exceptions are an agent doing something unsafe or wrong, a rate limit, or a lost connection.
  Then PAUSE it: a WIP commit on its branch, pushed, and a `PAUSED` note at the top of
  `## Handoff notes` saying what is done, measured and left, and resume from that note.
- **Check that an agent is alive before saying it runs** (ListAgents). One launched before a
  context continuation can be gone; on 2026-11-19 the orchestrator reported a stopped agent as
  running.
- **Every merge is gated** on a fresh clone on the node (`scripts/README.md` §4), and recorded.
- **Numbers, not predictions.** Report what was measured, with the binary's hash. A claim about a
  run that has not finished is not made.
- **The user decides** what changes the solver's default behaviour, a normative SPEC sentence, or
  `Explanation.t`. Give the options as a short table of consequences and a recommendation.
- **Run a Challenge series after a change that moves the solver on purpose** (recorded from the user's
  words of 2026-11-23): a merge that changes the default behaviour, the encoding or the
  search, so a gate whose artefact differences were intended or a lane re-recorded because the
  search changed, and before a paper or a release. Not after a byte-identical merge. Each series
  adds its row to `bench/series/HISTORY.md` and regenerates the README's performance section
  (`tools/compare/readme_table.py`).
- **How to report.** The user writes French, sometimes English; answer in the language of the
  message. Short and structured: what is done, what runs, what waits for a decision. A concrete
  example before a formula. When the user asks whether a claim holds under a criterion they
  name, answer on that criterion first.
- **No project jargon in a message to the user** (the user, 2026-12-04, "tu ne peux pas me
  parler avec le jargon que tu as inventé"). The words they did not understand were "T23
  (agent-cdcl)", "held-out", "les deux modes" and "--chrono". The sessions of this project
  have coined names the user never learned: roadmap IDs (`M19-config-T23`), agent names
  (`agent-cdcl`), D-numbers, switches and flags (`--chrono`, `BAGUETTE_PB_GATE`), arm labels
  (`Cf`, `defN`), and protocol words ("the held-out rule", "both modes", "a gate", "the
  lanes", "re-record"). In a message to the user, say what the thing is or does instead:
  "the task of making the search jump back as far as the learned clause allows", "on the 400
  Challenge instances kept aside for deciding defaults, with a rule written before the runs",
  "with and without proof", "a variant that goes back one level instead of jumping more than
  20". A D-number or a flag may follow the plain sentence in parentheses so the user can look
  it up, never replace it. The field's own vocabulary (CDCL, backjump, 1UIP, LBD, RUP,
  propagator, restart) is not jargon here. Does not apply to D-records, commits, WORKLOG and
  agent prompts, which are written for sessions.

### Mode autonome (when ~/.baguette-autonome exists)

The user is away and answers nothing. Recorded from the user's own words, 2026-11-20. It does
not apply when the file is absent, even if the user is slow to answer. A `Stop` hook
(`.claude/hooks/autonome.sh`, wired in `.claude/settings.local.json`) sends you back to work
while TODO rows remain.

- **No question to the user.** Every rule above that says "the user decides" (default
  behaviour, a normative SPEC sentence, `Explanation.t`) becomes: decide, and justify it
  afterwards.
- **A decision is a D-record**, written when it is taken, before the work that depends on it:
  the context, the options considered with their consequences, the choice, why, and how to
  revert it (the commit or the branch). Its title starts with `[AUTONOME]` so the user can
  grep them.
- **Prefer the reversible option** when two are close. A decision that changes the solver's
  default goes in its own commit, so that reverting it does not revert anything else.
- **Adding tasks**: at most 3 TODO rows per autonomous run, in an existing milestone, with
  "(ajouté en mode autonome le AAAA-MM-JJ)" in Notes. No new milestone.
- **When the user comes back**, a summary at the top of `## Handoff notes`: merged, running,
  blocked, added, and the list of `[AUTONOME]` decisions with one line each, the most
  consequential first. It is written for the user, so without project jargon (see "How to report").
- **A mission** (since 2026-12-04). When the user leaves with a precise goal, the goal and its order
  of work go in `docs/PLAN-AUTONOME.md`, with what was established with the user before leaving.
  While that file exists, the Stop hook sends the session back to its next unchecked step instead of
  the generic rule above (two agents, next TODO row), and an hourly wake-up created with CronCreate
  keeps the session going (session-only, it expires after 7 days). When the mission ends, the file
  moves to `docs/history/`.

---

## Rules for this codebase

### The machine has 15 GB of RAM, shared by every session running at once

*That machine is the laptop, which since 2026-10-23 only builds and typechecks
(`scripts/README.md` §1). On `fataepyc-06` (2 TB, shared) the caps below still apply: they are
test discipline as much as protection, and a suite that needs more than 4 GB has a bug.*

This is the constraint that has bitten this project hardest in practice. On 2026-09-16 a
`test_prop.exe` reached **14.9 GB RSS** and had to be killed by hand; later the same day
two more test binaries had to be killed at the ceiling. Each time it disrupted the user,
not just the session that caused it.

- **Run every suite under a cap.** `make`, `scripts/run_model_tests.sh` and
  `scripts/verify_proof.sh` now apply `ulimit -v 4000000` themselves. If you invoke a
  test binary or `dune runtest` directly, apply it yourself:

  ```sh
  (ulimit -v 4000000; timeout 900 dune runtest --root .)
  ```

- **A run that dies against the cap is a finding, not an obstacle.** Report it. Do not
  raise the cap to get past it. `MEM_CAP_KB` and `BAGUETTE_MEM_CAP_KB` exist for
  deliberate, explained exceptions and belong in `WORKLOG.md` when used.

- **No test may declare a wide domain.** This is almost always the cause. The order
  encoding is width-proportional (D-0028): `var 0..1000` is not a slightly larger test,
  it is a thousand ladder clauses and a proof that dwarfs the whole suite. Keep declared
  domains in the single or low double digits. If a property is only observable at width,
  `test/models/width_root_unsat.fzn` already exists for that at w=999 — it is deliberate,
  measured, and enough.

- **Report peak RSS** for your final run (`/usr/bin/time -v`, or `\time -f '%M'`).

### Proof discipline

- **Every propagation that prunes must be able to justify itself.** A propagator that
  narrows a domain without producing an `Explanation` is a bug, not an optimisation.
  There is no "add proof logging later" mode.
- **`red` is vacuous over a contradictory database, so the checker accepting one proves
  nothing there.** Measured on 3.0.2 (D-0053): with the database already contradictory, a
  `red` line is accepted with a **wrong** witness or with **no witness at all** — and a
  missing witness is only a `Warning` on stderr, which nothing here reads. Verify a `red`
  over a **satisfiable** model, or you have tested nothing. This bites any row that emits
  `red` after a conflict, not just M3.
- **`rup` is vacuous over a contradictory database too, and a satisfiable model is not the
  cure it is for `red`.** Measured on 3.0.2 (D-0066, D-0073): on `ne_eq_unsat` **all 8**
  `rup` lines accept a flipped literal, and on the **satisfiable** `chain_sat` **3 of 15**
  still do. What makes a `rup` line real is being load-bearing for a **later** line, not
  the model's answer — so pin a `rup` break to a measured line, never to a model.
- **A test that does not check the proof is half a test.** Any test that solves a model
  must also run `veripb` over the emitted proof. See `scripts/verify_proof.sh`.
- **Never weaken a test to make it pass.** If a model test starts failing, the propagator
  or the proof is wrong. Say so and stop; do not adjust the expected output.
- **`docs/SPEC.md` is the authority.** If the code and the spec disagree, that is a bug
  report against one of them — raise it, do not silently pick a side.
- Keep explanations *lazy where they are expensive*: see `docs/ARCHITECTURE.md`,
  "Deferred explanations".

### Optimise, but keep clarity

The user, 2026-10-23: optimise, "but needs to keep clarity for code expandability". The solver is
slow next to Chuffed and real inefficiencies must be fixed, so "not doing it" is not the default.
While doing it: state the new rule and why it is sound in the module header; keep one shared rule
rather than per-propagator variants; keep the layers separate (D-0026, D-0054); measure before and
after; say what the change costs in clarity as well as what it gains.

Amended 2026-11-30 (the user): a data structure that looks better is tested, and used if it is better
in practice. Less readable code is accepted when it is well documented (the layout and its invariant
in the module header). And the user is not a purist of one proof line per pruning: if the checker
accepts the proof the answer is correct, so a line is written when the checker needs it, decided by
measurement (proofs verified, checker time), while the propagator still produces its explanation and
the debug mode can write every line.

### A number holds in the context it was measured in

The user, 2026-12-04, asked that every session think about whether contexts are comparable before
reusing a number, from this project's experiments or from the literature ("l'adapter sans réfléchir
peut nous coûter très cher"). Two cases cost this project weeks.

- D-0219 kept the search that does not backjump because the CDCL loop lost three instances under the
  FIXED search, where the order re-takes every undone decision. The free search became the default on
  top of it, and every later measurement of learning (PB analysis, minimisation, retention, reasons,
  the optimisation guide) was taken on a search where learned clauses barely steer.
- D-0224 set the chronological-backtracking threshold at 20 levels from a pilot of four instances under
  the fixed search, starting from Nadel and Ryvchin's 100, which was measured on SAT competition
  instances by a SAT solver with no propagators, no proof and a far cheaper node.

The rule.

- Before a number (a measured loss, a threshold, a constant, a speed-up) is used as an argument or as a
  parameter, write where it was measured. That means the search, the defaults, the binary, the
  instances, with or without proof, and the solver. Then say whether the question at hand is in that
  context. If it is not, the number is a hypothesis, and it is measured here before anything rests on it.
- A constant taken from the literature or chosen on a pilot says so in the module header and in its
  D-record, with the context it came from, so the next session knows it was never measured here.
- A conclusion drawn under a default that has since changed is stale. When a default changes, list the
  records whose conclusions depended on it and measure them again before reusing them.
- Start from what the solver should do and why. A loss measured in another context does not overturn a
  principle, it only points at a cost to explain (the first case above).

Does not apply to a number measured in the very configuration the question is about. That number is the
evidence.

## The nodes are shared with the user's OTHER experiments

Since November 2026 baguette's runs go to `fataepyc-06` (git remote `node06`, bare repo
`/cluster/arthur/baguette.git`); `fataepyc-07` carries the user's other experiments (graph solvers,
`veripb`, Julia harnesses, the codes-cp side project) and is **off limits for baguette runs**. **Amended 2026-11-23 (the user): while it is idle, baguette campaigns may run on `fataepyc-07` too**, launched over `ssh` from fataepyc-06 (`/cluster` and the home directory are shared by the nodes; `/scratch` is local to each). Its other processes stay untouchable: on that day two `veripb` runs of another experiment had been running for ten days. Check `uptime` and `ps -u arthur` there before every campaign, and stop launching if another experiment starts. Both
run under the **same user**, often for hours or days, and other sessions share fataepyc-06 too. On 2026-10-28 a session cleaning up its own runs did `pkill -u arthur -f veripb` and
killed the `veripb` children of an experiment that had been running for hours. It had to be
restarted from scratch.

- **Never `pkill`, `killall`, or `kill` by pattern on the node. Not with `-u`, not with a
  bracketed regex, not for "obviously mine" names.** `veripb`, `main.exe`, `dune`, `timeout`
  are all names another experiment may be using.
- **Kill by PID, and only PIDs you launched.** Every detached run you start writes its PIDs
  to a pidfile next to its output (`echo $! > "$OUT/pid"`, or `pgrep -P` of your own
  `setsid` leader at launch time). Cleaning up is `kill $(cat "$OUT/pid")`, nothing else.
- **`ps` before you kill anything**, and read the list. If an experiment that is not yours
  is running, it has priority: do not launch, and ask before killing even your own if the
  cleanup could touch shared I/O.
- A process you cannot identify as yours by PID is not yours to kill.

**A session launched ON `fataepyc-06`** (possible since 2026-11-19) works in the clone
`/cluster/arthur/baguette`, runs its experiments directly, and pushes to the hub
`/cluster/arthur/baguette.git` and to GitHub. `/cluster` is persistent; `/scratch` can be wiped by a
node reset or crash, so it holds only proofs, run outputs and disposable clones, and a result worth
keeping is copied to `/cluster/arthur/baguette-results/`. The laptop-only rules above (15 GB, typecheck only)
do not apply to it; the sharing rules of this section do, more than ever. `scripts/README.md` is
the operating manual: the shell, detached runs, the gate, re-recording, the merge traps.

## Git

Several sessions share this checkout, so staging discipline matters more than usual.

- **Never `git add -A`, `git add .`, or `commit -a`.** Another session's half-finished
  work is almost certainly sitting in the tree next to yours. Run `git status`, look at
  what is there, and stage explicit paths.
- Commit in small pieces. A session that works for an hour without committing is a
  session whose work someone else will clobber.
- Prefix commits with the task ID: `M1-T7: int_lin_le propagator and its pol justification`.
- Milestones opened from 2026-11-02 on are named, `M<n>-<slug>` (`M8-bits-encoding`), and their
  tasks `M<n>-<slug>-T<k>`; the slug is what you grep for. M0 to M7 keep their bare numbers.
- Claim commits are their own commit (`claim: M1-T7`), pushed before the work starts.

## Environment note

The toolchain is installed and working. MiniZinc, Chuffed and GCS on the node, and where the
Challenge runs are recorded: `bench/challenge/README.md`.

- opam 2.6.0 at `~/.local/bin/opam`, switch `baguette` on OCaml 5.1.1
- **The checker is VeriPB 3.0.2** (the Rust build, **source `d5644ca4` of 2026-09-04 since
  D-0100** — the June build `78db9573` falsely rejected valid `rup` steps and is kept only as
  `veripb-3.0.2-78db9573`; a rejection now reads *"Checking error at"*, the June build said
  *"Verification error at"*, and every classifier recognises both) at `~/.cargo/bin/veripb`, and the
  solver emits `pseudo-Boolean proof version 3.0`. It is the **only** checker: D-0046
  removed format 2.0 and with it the Python VeriPB this project used to keep alongside.
  `scripts/checker.sh` is the single place that resolves which binary runs, and it
  documents the order; a **missing** checker is a FAILURE, never a skip.

  That one checker is now the **sole oracle** — a bug in it is a bug nothing here can
  see. D-0046 states that cost and accepted it; do not rediscover it as a surprise.

- **A lane that asserts a rejection must assert the checker's WORDING, at full strength.**
  An exit status cannot tell a JUDGEMENT from a parse error, and M2-T14 found four lanes
  green because a malformed artefact was refused on the grammar. Do not match on a
  fragment weaker than the claim either: on a RUP failure the checker says *"reverse unit
  propagation"*, which any other RUP failure in the proof would also match.

  *(This replaces the older rule "never match on one checker's wording alone" — M1-T46 —
  which existed because two checkers worded rejections differently. With one checker,
  matching its wording is correct. What survives is the sentence above.)*

Put `eval "$(opam env --switch=baguette)"` in your shell before building. On a fresh
machine, `scripts/bootstrap.sh` does the whole setup and is safe to re-run.
