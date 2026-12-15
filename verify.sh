#!/usr/bin/env bash
# Run in a fresh checkout with Lean (or elan) + Lake available.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export LEAN_ABORT_ON_PANIC=1
lake env lean --version
case "${1:-}" in
  --fetch)
    lake exe cache get \
      Mathlib.Algebra.Module.PID \
      Mathlib.RingTheory.Filtration \
      Mathlib.RingTheory.Ideal.Quotient.Index \
      Mathlib.RingTheory.Localization.Module \
      Mathlib.Algebra.Colimit.DirectLimit \
      Mathlib.Algebra.Module.Torsion \
      Mathlib.Algebra.Polynomial.BigOperators \
      Mathlib.Algebra.Polynomial.Degree.Operations \
      Mathlib.Algebra.Polynomial.Div \
      Mathlib.Algebra.Polynomial.Laurent \
      Mathlib.Algebra.Polynomial.SpecificDegree \
      Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup \
      Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected \
      Mathlib.Analysis.Calculus.ContDiff.Operations \
      Mathlib.Analysis.Calculus.Deriv.Prod \
      Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff \
      Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv \
      Mathlib.Analysis.Convex.Contractible \
      Mathlib.Analysis.SpecialFunctions.Sqrt \
      Mathlib.Analysis.SpecialFunctions.SmoothTransition \
      Mathlib.Data.Fintype.Card \
      Mathlib.Data.Matrix.Basic \
      Mathlib.Data.Matrix.Notation \
      Mathlib.Data.ZMod.Basic \
      Mathlib.GroupTheory.Coprod.Basic \
      Mathlib.GroupTheory.Coset.Card \
      Mathlib.GroupTheory.FiniteAbelian.Basic \
      Mathlib.GroupTheory.Finiteness \
      Mathlib.GroupTheory.Nilpotent \
      Mathlib.GroupTheory.OrderOfElement \
      Mathlib.GroupTheory.Perm.Fin \
      Mathlib.GroupTheory.Perm.ViaEmbedding \
      Mathlib.GroupTheory.PresentedGroup \
      Mathlib.GroupTheory.SemidirectProduct \
      Mathlib.GroupTheory.Solvable \
      Mathlib.GroupTheory.SpecificGroups.Alternating \
      Mathlib.GroupTheory.SpecificGroups.ZGroup \
      Mathlib.GroupTheory.Sylow \
      Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
      Mathlib.LinearAlgebra.Prod \
      Mathlib.LinearAlgebra.Quotient.Basic \
      Mathlib.Order.Filter.AtTopBot.Basic \
      Mathlib.Order.Filter.Germ.Basic \
      Mathlib.RingTheory.Coprime.Lemmas \
      Mathlib.RingTheory.Finiteness.Nakayama \
      Mathlib.RingTheory.Finiteness.Quotient \
      Mathlib.RingTheory.Jacobson.Ring \
      Mathlib.RingTheory.Localization.Ideal \
      Mathlib.RingTheory.Polynomial.GaussLemma \
      Mathlib.RingTheory.Polynomial.UniqueFactorization \
      Mathlib.RingTheory.PrincipalIdealDomain \
      Mathlib.Tactic.Group \
      Mathlib.Tactic.Linarith \
      Mathlib.Topology.ContinuousMap.Weierstrass \
      Mathlib.Topology.MetricSpace.HausdorffDimension \
      Mathlib.Topology.MetricSpace.Thickening \
      Mathlib.Topology.TietzeExtension ;;
  '') ;;
  *) echo 'Usage: bash verify.sh [--fetch]' >&2; exit 2 ;;
esac
echo 'Checking mathematical sources for explicit proof escapes'
if grep -nE '(^|[^a-zA-Z0-9_])(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)([^a-zA-Z0-9_]|$)' BoundaryKernels.lean BoundaryKernels/*.lean ReadV9.lean ReadSquare.lean; then
  echo 'A flagged token was found. Inspect the indicated lines.' >&2
  exit 1
fi
echo 'Building the project'
lake build
echo 'Auditing safe declarations and their transitive dependencies'
lake env lean --tstack=65536 --trust=0 -DwarningAsError=true Audit.lean
echo 'Replaying the project into a fresh environment'
lake env lean --tstack=65536 -DwarningAsError=true --run Replay.lean
echo 'Checking repeated declarations and module counts'
lake env lean --tstack=65536 -DwarningAsError=true --run Inventory.lean
echo 'Checking the v9 client'
lake env lean --tstack=65536 --trust=0 -DwarningAsError=true ReadV9.lean
echo 'Applying the new implication to the first cyclic example'
lake env lean --tstack=65536 --trust=0 -DwarningAsError=true ReadSquare.lean
echo 'All project checks passed.'
