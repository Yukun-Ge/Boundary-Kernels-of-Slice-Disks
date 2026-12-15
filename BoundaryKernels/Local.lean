import BoundaryKernels.Capped

/-!
A second way of handling local knotting. This one uses only the marked
fundamental group identification for a local sum, as in the manuscript.
No continuous retraction of the inserted piece is assumed in this route.
-/
noncomputable section
namespace BK.Geo.Pair
open Square
variable {B Y Z W : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] {G H : Type} [Group G] [Group H]

/-- A marked calculation of the group of a locally modified complement.
The boundary is marked by a homeomorphism. The ambient space and the two
subsets are arbitrary, so applicability to a disk is a geometric obligation. -/
structure SumMark (S D : Set W) (i : C(B,Y)) (x : B) (s : Sphere G) (m : Pi1 (i x)) where
  e : B ≃ₜ Rim S D
  group : Pi1 (boundary S D (e x)) ≃* s.SumGroup m
  square : ∀ a, group (induced (boundary S D) (e x) (induced (e : C(B,Rim S D)) x a)) =
    s.stabilize m (induced i x) a

variable {S D D' : Set W} {i : C(B,Y)} {k : C(B,Z)} {x : B}
  {s : Sphere G} {t : Sphere H} {m : Pi1 (i x)} {n : Pi1 (k x)}

def SumMark.arrow (p : SumMark S D i x s m) := (boundary S D).comp (p.e : C(B,Rim S D))

theorem SumMark.unchanged (p : SumMark S D i x s m) (F : Type) [Group F] :
    (induced p.arrow x).ker = (induced i x).ker ∧
    (Blocked (induced p.arrow x) F ↔ Blocked (induced i x) F) := by
  have comm (a : Pi1 x) : p.group (induced p.arrow x a) =
      s.stabilize m (induced i x) a := by
    unfold arrow
    rw [induced_comp]
    exact p.square a
  constructor
  · rw [← s.stabilize_kernel m (induced i x)]
    ext a
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← comm,← map_one p.group,p.group.injective.eq_iff]
  · rw [← s.stabilize_blocked m (induced i x)]
    constructor
    · exact transport (MulEquiv.refl _) p.group comm
    · apply transport (MulEquiv.refl _) p.group.symm
      intro a
      exact p.group.symm_apply_eq.mpr (comm a).symm

/-- Both kernels are compared with fixed markings. The forbidden homeomorphism
itself may move the entire boundary and need not respect either marking. -/
theorem local_exclusion [PathConnectedSpace B] (v : Short.Verdict i k x)
    (p : SumMark S D i x s m) (q : SumMark S D' k x t n) :
    (induced q.arrow x).ker = (induced p.arrow x).ker ∧
    ¬ ∃ f : W ≃ₜ W, Carries S D' D f := by
  have hp := p.unchanged S3
  have hq := q.unchanged S3
  refine ⟨hq.1.trans (v.1.trans hp.1.symm),?_⟩
  have new : Blocked (induced q.arrow x) S3 := hq.2.mpr v.2.1
  have old : ¬ Blocked (induced p.arrow x) S3 := fun h => v.2.2.1 (hp.2.mp h)
  exact exclude S D' new old ⟨q.e,over_refl q.arrow⟩ ⟨p.e,over_refl p.arrow⟩

end BK.Geo.Pair

namespace BK.Geo
variable {G H : Type} [Group G] [Group H]

private theorem closure_le (g r : G) :
    Subgroup.normalClosure {g * r * g⁻¹} ≤ Subgroup.normalClosure {r} := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  have hn : (Subgroup.normalClosure ({r} : Set G)).Normal := inferInstance
  exact hn.conj_mem r (Subgroup.subset_normalClosure (Set.mem_singleton _)) g

theorem conjugate_closure (g r : G) :
    Subgroup.normalClosure {g * r * g⁻¹} = Subgroup.normalClosure {r} := by
  apply le_antisymm (closure_le g r)
  have h := closure_le g⁻¹ (g * r * g⁻¹)
  rw [show g⁻¹ * (g * r * g⁻¹) * g⁻¹⁻¹ = r from by group] at h
  exact h

/-- A different choice of endpoint parallels imposes precisely the same
saddle condition, including the assertion that there are no extra relations. -/
theorem same_saddle (v : G →* H) (x m w : G) (a b : ℤ) :
    Saddle v (x * (x ^ a * w * m ^ b) * m⁻¹ * (x ^ a * w * m ^ b)⁻¹) ↔
    Saddle v (x * w * m⁻¹ * w⁻¹) := by
  rw [parallel_powers]
  simp only [Saddle, conjugate_closure]

/-- The canonical free birth has the extension property used in both proofs. -/
theorem free_birth : Birth (Monoid.Coprod.inl : G →* Attach.Pre G) Attach.fresh := by
  intro T _ f x
  let p : Attach.Pre G →* T := Monoid.Coprod.lift f (FreeGroup.lift (fun _ : Unit => x))
  refine ⟨p,rfl,?_⟩
  simp only [p,Attach.fresh,Monoid.Coprod.lift_apply_inr,FreeGroup.lift.of]

theorem quotient_saddle (r : G) :
    Saddle (QuotientGroup.mk' (Subgroup.normalClosure {r})) r :=
  ⟨QuotientGroup.mk'_surjective _,QuotientGroup.ker_mk' _⟩

end BK.Geo


namespace BK.Geo.Check
open Square
/-- Values in the table of the accompanying note. Labels in the note are
one-based. The five nonidentity inputs are M, N, (13), MN, NM, in that order. -/
def third : S3 := Equiv.swap 0 2

def row (x : S3) : S3 × S3 × S3 :=
  let w := word M3 N3 x
  (w,w * M3 * w⁻¹,w⁻¹ * M3 * w)

set_option maxHeartbeats 1000000 in
theorem table :
    row 1 = (third,N3,N3) ∧ row M3 = (N3*M3,third,N3) ∧
    row N3 = (1,M3,M3) ∧ row third = (M3*N3,N3,third) ∧
    row (M3*N3) = (M3,M3,M3) ∧ row (N3*M3) = (N3,third,third) := by
  decide +kernel

end BK.Geo.Check

