#!/usr/bin/env bash
# The Lean verification: builds the library and runs the guards of this
# repository. Exits with a non-zero status at the first failure.
#
#     bash scripts/check_all.sh
#
# The comparison of the statements with the paper has its own script,
# scripts/check_statements.sh.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build the library, with warnings as errors =="
lake build --wfail SpatioTemporalDrift StatementCheck

echo
echo "== no placeholder in the sources =="
if grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|\bunsafe\b|\bimplemented_by\b' \
     SpatioTemporalDrift SpatioTemporalDrift.lean StatementCheck StatementCheck.lean; then
  echo "placeholder found in the sources" >&2
  exit 1
fi
echo "none"

echo
echo "== no changed heartbeat limits =="
if grep -rnE '\b(synthInstance\.)?maxHeartbeats\b|\bmaxRecDepth\b' \
     SpatioTemporalDrift SpatioTemporalDrift.lean StatementCheck StatementCheck.lean; then
  echo "changed resource limit found in the sources" >&2
  exit 1
fi
echo "none"

echo
echo "== the roots reach every module =="
python3 -I scripts/check_library_root.py

echo
echo "== axioms =="
lake env lean scripts/axioms.lean

echo
echo "== second pass of the kernel over all proofs =="
mapfile -t modules < <(find SpatioTemporalDrift.lean StatementCheck.lean SpatioTemporalDrift \
  StatementCheck -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
lake env "$(lean --print-prefix)/bin/leanchecker" "${modules[@]}"
echo "KERNEL REPLAY OK (${#modules[@]} modules)"

echo
echo "== the proof graph of the manuscript =="
python3 -I scripts/build_proof_graph.py

echo
echo "== the documents =="
python3 -I scripts/check_doc_links.py
python3 -I scripts/check_markdown_math.py
python3 -I scripts/check_declarations.py

echo
echo "ALL CHECKS PASSED"
