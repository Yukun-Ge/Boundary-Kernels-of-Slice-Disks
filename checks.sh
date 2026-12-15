#!/usr/bin/env bash
# Reproduction of the finite and polynomial calculations only.
set -euo pipefail
cd "$(dirname "$0")"
python3 -BS check_revision.py | cmp - check_revision_expected.txt
echo "Manuscript v9.2 identities and finite tests matched."
cd checks
python3 -BS verify.py | cmp - expected.txt
python3 -BS verify.py --emit | cmp - a5_word.json
python3 -BS replay.py | cmp - replay_expected.txt
python3 -BS emit_tree.py | cmp - ../BoundaryKernels/Leaves.lean
python3 -BS emit_rows.py | cmp - ../BoundaryKernels/Rows.lean
echo "Five archived output and source comparisons matched."
