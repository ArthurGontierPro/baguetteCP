#!/usr/bin/env bash
# One-time setup of the OCaml toolchain for baguette.
# Safe to re-run: every step checks before acting.
#
#   scripts/bootstrap.sh            the `baguette` switch: dev, gate, every test
#   scripts/bootstrap.sh --flambda  ALSO the `baguette-flambda` switch (D-0302)
#
# --flambda creates a second switch, `baguette-flambda`: OCaml 5.1.1 built with flambda
# (ocaml-variants.5.1.1+options + ocaml-option-flambda) and dune alone, the only package
# the solver needs. It is for `make release-flambda`, the release profile with
# the root `dune` file's -O3 in effect: 8.6 % fewer instructions than `make release` in geometric mean on
# twelve lane instances (D-0302). It never replaces `baguette`: the dev profile, `make
# check` and the gate build there. Building the switch takes about ten minutes.
#
# Installs opam into ~/.local/bin if it is missing, creates the opam switch `baguette` on
# OCaml 5.1.1, installs dune, menhir, ocamlformat 0.26.1 and ocaml-lsp-server (at most 16
# parallel jobs, the node rule), then looks for veripb through scripts/checker.sh. It does NOT install veripb: a missing checker is
# a warning here and a failure of every proof test later. Exit 0 when the toolchain is in
# place; any failing step stops the script with that step's status (set -e).
set -euo pipefail

FLAMBDA=0
case "${1:-}" in
  --flambda) FLAMBDA=1 ;;
  "") ;;
  *) echo "usage: scripts/bootstrap.sh [--flambda]" >&2; exit 2 ;;
esac

SWITCH_NAME="baguette"
FLAMBDA_SWITCH="baguette-flambda"
OCAML_VERSION="5.1.1"
# At most 16 parallel jobs: the compute nodes are shared and their rule is no -j above 16
# (CLAUDE.md, "The nodes are shared"). OPAMJOBS also bounds the dune builds opam runs.
JOBS="$(nproc)"
[ "${JOBS}" -gt 16 ] && JOBS=16
export OPAMJOBS="${JOBS}"

say() { printf '\033[1m==>\033[0m %s\n' "$*"; }

export PATH="${HOME}/.local/bin:${PATH}"

if ! command -v opam >/dev/null 2>&1; then
  say "opam not found — installing the release binary to ~/.local/bin"
  mkdir -p "${HOME}/.local/bin"
  VER="$(curl -fsSL -o /dev/null -w '%{url_effective}' \
        https://github.com/ocaml/opam/releases/latest | sed 's|.*/tag/||')"
  curl -fsSL -o "${HOME}/.local/bin/opam" \
    "https://github.com/ocaml/opam/releases/download/${VER}/opam-${VER}-x86_64-linux"
  chmod +x "${HOME}/.local/bin/opam"
  say "installed opam ${VER}"
else
  say "opam present: $(opam --version)"
fi

if [ ! -d "${HOME}/.opam" ]; then
  say "initialising opam (this takes a few minutes)"
  opam init --bare --disable-sandboxing --no-setup -y
fi

eval "$(opam env 2>/dev/null || true)"

if ! opam switch list --short | grep -qx "${SWITCH_NAME}"; then
  say "creating switch ${SWITCH_NAME} on OCaml ${OCAML_VERSION}"
  opam switch create "${SWITCH_NAME}" "ocaml-base-compiler.${OCAML_VERSION}" -y -j "${JOBS}"
fi

opam switch set "${SWITCH_NAME}"
eval "$(opam env --switch=${SWITCH_NAME})"

say "installing build and dev dependencies"
opam install -y -j "${JOBS}" dune menhir ocamlformat.0.26.1 ocaml-lsp-server

if [ "${FLAMBDA}" = 1 ]; then
  if ! opam switch list --short | grep -qx "${FLAMBDA_SWITCH}"; then
    say "creating switch ${FLAMBDA_SWITCH} (OCaml ${OCAML_VERSION} with flambda)"
    opam switch create "${FLAMBDA_SWITCH}" --no-switch -y -j "${JOBS}" \
      --packages="ocaml-variants.${OCAML_VERSION}+options,ocaml-option-flambda"
  fi
  # The same dune as the main switch, so both build the tree the same way.
  opam install --switch="${FLAMBDA_SWITCH}" -y -j "${JOBS}" \
    "dune.$(opam exec --switch=${SWITCH_NAME} -- dune --version)"
  opam exec --switch="${FLAMBDA_SWITCH}" -- ocamlopt -config | grep -qx 'flambda: true'
  say "switch ${FLAMBDA_SWITCH} has flambda: make release-flambda"
fi

say "checking veripb"
# scripts/checker.sh is the single source of truth for which checker this project
# uses and in what order it looks; do not re-implement the search here.
# shellcheck source=checker.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/checker.sh"
if baguette_resolve_veripb; then
  say "veripb present at ${VERIPB}"
  "${VERIPB}" --version 2>&1 | grep -i version | head -1 | sed 's/^/  /'
else
  echo "WARNING: no veripb found. The proof tests will FAIL (they do not skip)." >&2
  baguette_veripb_diagnostic
fi

cat <<'MSG'

Done. Add this to your shell profile if it is not there already:

    eval "$(opam env)"

Then:

    make build
    make test
MSG
