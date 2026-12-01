# MACHINE LIMIT: this box has 15 GB of RAM, shared by every concurrent session.
# On 2026-09-16 a test binary reached 14.9 GB RSS and had to be killed by hand; later
# the same day two more had to be killed at the ceiling. Warning sessions about it
# twice did not work, so the cap is enforced here instead of documented elsewhere.
#
# Every target that RUNS something applies it. A run that dies against this cap is a
# finding to report -- a test that needs more than 4 GB is a test with a wide declared
# domain, and the order encoding is width-proportional (D-0028). Raise MEM_CAP_KB only
# with a reason you are willing to write into WORKLOG.md.
#
# M7-T1: this cap survives the un-limiting, and deliberately. It is about GATE TIME on a
# shared development box, not about what the solver can do -- the solver's own width and
# direct-encoding refusals are gone by default (lib/proof/encoding.ml), and nothing here
# constrains a run on the corpus node. People only run gates they can afford, so `make
# check` stays cheap.
#
# It is now switchable off as well as up:
#
#   make test MEM_CAP_KB=16000000   # a bigger cap
#   make test MEM_CAP_KB=none       # no ulimit at all (the 2 TB node)
#
# On the dev box, a run that dies against the default is still a FINDING to report and
# not a cap to raise.
MEM_CAP_KB ?= 4000000

# `ulimit -v N &&`, or a no-op when MEM_CAP_KB is none/unlimited/0. Recipes say $(CAP)
# where they used to say the bare `ulimit -v ... &&`.
CAP := $(if $(filter none unlimited 0,$(MEM_CAP_KB)),:,ulimit -v $(MEM_CAP_KB)) &&

# Passed down so a script invoked from a recipe agrees with the recipe.
export BAGUETTE_MEM_CAP_KB = $(MEM_CAP_KB)

.PHONY: build release release-flambda test unit models models-free scp check fmt fmt-check lint determinism unlimit selftests clean proof bootstrap bench diff scaling factor e2e sym

build:
	dune build

# M11-complexity-T16 (D-0171). The MEASURED binary: the solver alone, built with dune's
# release profile into its own build directory, so it neither fights the dev `_build/`
# (a separate tree, a separate lock) nor changes what `dune build`, `make check` or a
# worktree's `--root .` produce. dune's dev profile compiles libraries with -opaque, i.e.
# without cross-module inlining; release does not, which takes ~17 % of the instructions
# per node off (D-0171 has the numbers) and writes the same bytes as dev.
#
#   make release   ->   _build_release/default/bin/main.exe
#
# Every harness takes it by variable: BAGUETTE= for compare_run.sh, corpus_run.sh,
# run_bench.sh and the suites' scripts, BIN= (or --bin) for diff_lane.sh / scaling_lane.sh.
# Release does NOT turn warnings into errors, so it is never the gate: dev is.
# Record the binary's md5 beside every series measured with it.
release:
	dune build --root . --profile release --build-dir _build_release bin/main.exe
	@md5sum _build_release/default/bin/main.exe

# M20-pernode-T3 (D-0302). The same release profile built on the FLAMBDA switch, where the
# root `dune` file's -O3 takes effect: 8.6 % fewer instructions than `make release` in geometric
# mean on twelve lane instances, same stdout, .opb and .pbp, a 15 MB binary where release is 9 MB
# and a 15 s build where release is 6 s. Its own build directory, so it fights neither `_build/` nor
# `_build_release/`. The switch: `scripts/bootstrap.sh --flambda`. On the plain switch -O3 is
# ignored without a word, so `make release` writes the bytes it wrote before.
#
#   make release-flambda   ->   _build_release_flambda/default/bin/main.exe
release-flambda:
	opam exec --switch=baguette-flambda -- dune build --root . --profile release --build-dir _build_release_flambda bin/main.exe
	@md5sum _build_release_flambda/default/bin/main.exe

unit:
	$(CAP) dune runtest --force

models: build
	$(CAP) ./scripts/run_model_tests.sh

# M19-config-T1 (D-0261): every model again under the free search, the default since D-0261:
# proof verified, status and objective as the fixed search's, the printed solution checked
# by a second proved run (scripts/free_model_tests.sh says what and why).
models-free: build
	$(CAP) ./scripts/free_model_tests.sh

# M23-inputs (D-0230): the .scp models, each proof checked by veripb and each answer judged
# against the .scp alone (tools/scp/validate.py).
scp: build
	$(CAP) ./scripts/run_scp_tests.sh

# Unit tests and model tests. Model tests include proof checking with veripb.
test: unit models models-free scp

# The explicit fixer. Rewrites files. NOT in the gate -- see fmt-check and M1-T64.
fmt:
	@command -v ocamlformat >/dev/null 2>&1 && dune build @fmt --auto-promote || \
	  echo "ocamlformat not installed; skipping (opam install ocamlformat)"

# The gate's formatting check (M1-T64). VERIFIES; it does not fix.
#
# `check` used to depend on `fmt`, which auto-promotes -- so an unformatted commit was
# never anybody's failure, it was silently repaired in the next person's working tree,
# and on 2026-09-17 that is exactly how one session's formatting debt ended up inside
# another's unrelated commit while two more sessions separately reported the same files.
# Its self-test runs FIRST, the same discipline `lint` follows: a guard nobody has seen
# fail is not yet a guard.
fmt-check:
	./scripts/check_fmt.sh --self-test
	./scripts/check_fmt.sh

# The declared-width lint (M1-T53's sibling). Its self-test runs FIRST and on every
# gate, so the guard re-proves it can fail before it is trusted to pass -- three test
# binaries died at the memory ceiling because a width went unnoticed, and the first
# draft of this lint waved the real line through.
lint:
	./scripts/check_test_widths.py --self-test
	./scripts/check_test_widths.py

# Artefact determinism (M2-T12): two runs of the same binary on the same model must
# agree byte for byte. Needs bin/main.exe, hence the `build` dependency -- `dune runtest`
# does not build it, which is the trap CLAUDE.md records. Self-test first, as `lint` and
# `fmt-check` do. It deliberately compares runs against EACH OTHER rather than against a
# stored digest: a committed hash would be wrong on the next legitimate proof change
# (M1-T29 moved 14 of 34 .pbp files, correctly) and would train people to re-bless it.
determinism: build
	$(CAP) ./scripts/check_determinism.sh --self-test
	$(CAP) ./scripts/check_determinism.sh

# M7-T1. The un-limiting lane: the width refusal is gone from the default build, the
# DIAGNOSTIC that replaced it fires, and the refusal is still reachable by flag and by
# environment variable. Needs bin/main.exe, hence `build`. Self-test first, as `lint`,
# `fmt-check` and `determinism` do -- a guard nobody has watched fail is not yet a guard.
#
# Its over-wide model is generated into a temp directory and deleted: test/models/ is
# still forbidden a wide domain by `lint`, and that rule is about gate time rather than
# about what the solver can do. Measured cost of this target: ~3 s, one veripb run.
unlimit: build
	$(CAP) ./scripts/check_unlimited.sh --self-test
	$(CAP) ./scripts/check_unlimited.sh

# M7-T4 / M6-T4. The two measurement harnesses carry their own self-tests, because a
# harness's failures look exactly like findings about the solver (D-0069) and nothing in
# `test/` exercises a shell script. Both run without minizinc: corpus_selftest.sh tests
# the id and bucket logic alone, compare_selftest.sh stubs the flattener when it is
# absent and says so rather than skipping.
selftests: build
	$(CAP) ./scripts/corpus_selftest.sh
	$(CAP) ./scripts/compare_selftest.sh

# The gate. Run this before every commit.
#
# The verdict line is CONDITIONAL, and that is the point. `check_fmt.sh` treats a missing
# ocamlformat as a loud skip rather than a failure -- a deliberate asymmetry with
# checker.sh, argued in that script's own header: veripb verifies a correctness property
# so a missing one makes the run worthless, ocamlformat verifies a cosmetic one so
# refusing to run the gate without it would block real work over whitespace. That
# reasoning is sound and this does not overturn it.
#
# What it fixes is narrower: the banner announcing the skip scrolls past, and `check: ok`
# was printed anyway -- so the ONE line a hurried human or a CI log reads said the gate
# passed when part of it had not run. On 2026-09-18 the orchestrator hit exactly this,
# having forgotten `eval "$$(opam env --switch=baguette)"`. A gate that reports a pass it
# did not earn is this project's signature failure mode (D-0020, D-0030: a lane rejected
# without the checker ever judging an inference is not a pass), and it does not stop being
# that because the unearned part is only whitespace.
#
# Still exit 0 when ocamlformat is absent. The skip is allowed; claiming it did not happen
# is not.
check: fmt-check build lint determinism unlimit selftests test
	@if command -v ocamlformat >/dev/null 2>&1; then \
	  echo "check: ok"; \
	else \
	  echo "=========================================================================="; \
	  echo "check: ok EXCEPT formatting, which was NOT verified -- ocamlformat was not"; \
	  echo "       on PATH, so fmt-check skipped. This is not a full gate pass."; \
	  echo "       Fix: eval \"\$$(~/.local/bin/opam env --switch=baguette)\" and re-run."; \
	  echo "=========================================================================="; \
	fi

# Solve one model and verify its proof end to end.
#   make proof FZN=test/models/trivial_sat.fzn
proof: build
	@test -n "$(FZN)" || { echo "usage: make proof FZN=path/to/model.fzn"; exit 2; }
	$(CAP) ./scripts/verify_proof.sh "$(FZN)"

bootstrap:
	./scripts/bootstrap.sh

clean:
	dune clean
	rm -rf test/out _build_release _build_release_flambda

# Measurement, deliberately NOT a dependency of `check`: a benchmark that gates a
# commit becomes a flaky test. M3-T5. Pass arguments through, e.g.
#   make bench ARGS="-r 9"
# Read bench/README.md first -- in particular, on the current models 23 of the 38 rows
# are at the process floor, so their timing columns measure exec and not this solver.
bench: build
	$(CAP) ./bench/run_bench.sh $(ARGS)

# M11-complexity-T2 (D-0141). The two lanes of the M11 pass, deliberately NOT part of
# `check` (25 s): the differential lane's fast tier is 189 runs of real instances (about
# three minutes on fataepyc-06 at -j 16; a laptop is not where runs go), its slow tier and
# debug pass add D-0140's six instances and BAGUETTE_DEBUG=1, and the scaling lane needs
# perf and runs of up to 40 000 nodes. A batch agent runs `make diff ARGS="-j 16"` after
# each change; the gate script runs, right after `make check`,
#
#   make diff ARGS="--tier all -j 16"    # hard: fails on any difference
#   make diff ARGS="--debug --tier all -j 16"   # BAGUETTE_DEBUG=1 at <= 1 500 nodes, ~7 min
#   make scaling ARGS="-j 16"            # ENFORCING since M11-complexity-T6 (D-0160)
#
# `make diff` FAILS on any difference from bench/diff/reference/; the rule for
# re-recording it (never to make it pass) is in D-0141 and in the script's header.
# Everything both lanes read is in the repository (bench/diff/corpus/, 958 KB gz).
diff: build
	$(CAP) ./scripts/diff_lane.sh $(ARGS)

scaling: build
	$(CAP) ./scripts/scaling_lane.sh --enforce $(ARGS)

# The PER-NODE FACTOR lane (M17-bench-series-T6, D-0256): baguette's instructions per node (per
# failure where the trees differ) against Gecode's on the same instance, in four configurations
# (default and --cdcl, with and without proof), every proof checked. INFORMATION, never a gate:
# it fails only on a crashed run or a rejected proof. Node only (perf, the MiniZinc bundle). It
# measures the RELEASE binary, as D-0207 did. No $(CAP) on the recipe: the lane caps each solver run
# at BAGUETTE_MEM_CAP_KB itself, and the checker at 32 GB, which a 4 GB cap on the lane would forbid.
#   make factor ARGS="-j 8 /scratch/arthur/<run>"            # compared with bench/factor/reference.tsv
#   make factor ARGS="--record -j 8 /scratch/arthur/<run>"   # re-record it, in its own commit
factor: release
	BIN=_build_release/default/bin/main.exe ./scripts/factor_lane.sh $(ARGS)

# The END-TO-END lane (M14-e2e-verification-T2, D-0176): the covered test models through
# CakeML's verified encoder and checker, the mutation controls, and the translator against
# Gecode/CP-SAT. Node only (cake_pb_cp and the MiniZinc bundle live there); not in `check`.
#   make e2e ARGS="-j 8 /scratch/arthur/<run>"
# NOT under $(CAP), deliberately: cake_pb_cp reserves its whole CakeML heap as virtual memory
# at start-up, and under `ulimit -v 4000000` it refuses every model ("failed to allocate
# sufficient CakeML heap and stack space", measured 2026-11-20). baguette itself still runs
# under the 4 GB cap inside tools/e2e/chain.sh, and every run of the lane is under systemd's
# MemoryMax=32G, which bounds real memory instead.
e2e: build
	./scripts/e2e_lane.sh $(ARGS)

# The SYMMETRY lane (M15-symmetry-T2, D-0179): dejavu beside baguette, each symmetry-breaking
# cut re-derived in the merged proof, checked by veripb against the ORIGINAL .opb, plus the
# mutation controls. Node only (dejavu, MiniZinc); not in `check`.
#   make sym ARGS="-j 8 /scratch/arthur/<run>"      add --big for QR48 (about five minutes)
# NOT under $(CAP): dejavu on QR48 takes about 4 GB. Every step runs under systemd's
# MemoryMax=32G instead (scripts/sym_lane.sh).
sym: build
	./scripts/sym_lane.sh $(ARGS)
