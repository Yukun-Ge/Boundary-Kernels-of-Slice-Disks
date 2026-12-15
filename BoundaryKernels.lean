import BoundaryKernels.SkinDerived
import BoundaryKernels.SkinWitness
import BoundaryKernels.BoundaryTheorem
import BoundaryKernels.RoundedTower
import BoundaryKernels.RoundedTests
import BoundaryKernels.MarkedTests
import BoundaryKernels.MarkedTower
import BoundaryKernels.Tests
import BoundaryKernels.Stages
import BoundaryKernels.Sixty
import BoundaryKernels.Inputs
import BoundaryKernels.Cyclic
import BoundaryKernels.Malcev
import BoundaryKernels.Transfer
import BoundaryKernels.GeneralCover
import BoundaryKernels.Tower
import BoundaryKernels.Unbounded
import BoundaryKernels.Least
import BoundaryKernels.Exact
import BoundaryKernels.Alexander
import BoundaryKernels.Family
import BoundaryKernels.Ordered
import BoundaryKernels.Tube
import BoundaryKernels.V9Disk
import BoundaryKernels.V9Split

/-!
# Boundary kernel verification

For the v9 additions see BK.V9.propositionA_disk, BK.V9.height_to_finite
and BK.V9.metabelian_splitting. ReadV9.lean displays the inputs.

The main formalized group-map theorems are BK.Rational.theorem_1_1,
BK.Prescribe.theorem_1_3 and BK.Prescribe.theorem_5_2.
BK.Small.table verifies all three detecting orders and counts.
The disk results are BK.Geo.Skin.Ball.realization, tower, family and prescription.
BK.Geo.Skin.Example.test Ball.preserve Ball.disk_family checks a compact input. The coordinate theorem is BK.Geo.Round.expanded.
It uses the free face at time zero, with the cap at the opposite end.
An earlier conditional geometric result is BK.Geo.Grid.square_cover.
Its common-rim corollary is BK.Geo.Grid.Result.on_complements.
The two-open-set theorem is BK.Geo.Grid.svk. A concrete flat geometry
is computed in BK.Geo.Grid.Normal.four. The specific trefoil and other knot identifications
are separate from the geometric construction with general coordinate inputs.
See the scope statement in README.md for the exact geometric inputs.
-/
namespace BK.Square

theorem comm_all3 : ¬ Blocked (boundary comm) S3 := by
  rintro ⟨ρ,hρ,hno⟩
  have hp : 0 < defect (boundary comm) S3 :=
    Nat.card_pos_iff.mpr ⟨⟨⟨ρ,hρ,hno⟩⟩,
      Finite.of_equiv _ (Equiv.ofBijective _ (toFailure_bijective comm (F := S3)))⟩
  rw [defect_comm3] at hp
  exact (lt_irrefl 0) hp

theorem linear_vs_comm (m : Disk linear) (n : Disk comm) :
    ¬ StableIso (boundary linear) (boundary comm) m n := by
  rintro ⟨S,T,gS,gT,s,t,a,b,h⟩
  have hs := (s.stabilize_blocked m _ (F := S3)).mpr blocked3
  exact comm_all3 ((t.stabilize_blocked n _).mp (transport a b h hs))

/-- All three boundary arrows have the same nontrivial kernel and
are pairwise distinguishable after arbitrary meridional stabilizations. -/
theorem three_arrows :
    (boundary linear).ker = old.ker ∧
    (boundary comm).ker = old.ker ∧
    (∃ b : Boundary, old b = 1 ∧ b ≠ 1) ∧
    (∀ m n, ¬ StableIso (boundary linear) old m n) ∧
    (∀ m n, ¬ StableIso (boundary comm) old m n) ∧
    (∀ m n, ¬ StableIso (boundary linear) (boundary comm) m n) :=
  ⟨same_kernel linear, same_kernel comm, old_kernel_nontrivial,
    square3.2.2, square4.2.2, linear_vs_comm⟩

/-- Proposition 3.3, algebraic conclusions, including both exact counts. -/
theorem proposition_3_3 :
    (boundary comm).ker = old.ker ∧
    (∃ e : Alexander T ≃* Alexander (Disk comm),
      (∀ a : Alexander Boundary, e (Amap old a) = Amap (boundary comm) a) ∧
      (∀ a : Alexander T, e (deck μ a) = deck (inc comm μ) (e a))) ∧
    defect old S4 = 0 ∧ defect (boundary comm) S4 = 24 ∧
    ∀ m n, ¬ StableIso (boundary comm) old m n :=
  ⟨same_kernel comm, alexander_map, defect_onto old old_onto, defect4, square4.2.2⟩

end BK.Square
