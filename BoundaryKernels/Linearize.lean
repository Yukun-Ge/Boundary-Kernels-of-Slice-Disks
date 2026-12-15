import BoundaryKernels.Affine
import BoundaryKernels.Choose

namespace BK
namespace Forward
open Monoid.Coprod
variable {G H : Type} [Group G] [Group H] (m : G) (c : ℕ → ℤ) (r : ℕ) (d : ℤ) (b : G)
def newX := QuotientGroup.mk' (R m c r d b) Attach.fresh

theorem constraint :
    relation c r d (j m c r d b m) (j m c r d b b) (newX m c r d b) = 1 := by
  have h : QuotientGroup.mk' (R m c r d b) (raw m c r d b) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [raw, map_relation] at h
  exact h

theorem extend (q : G →* H) (X : H) (he : relation c r d (q m) (q b) X = 1) :
    ∃ f : Out m c r d b →* H, f.comp (j m c r d b) = q ∧ f (newX m c r d b) = X := by
  let p : Attach.Pre G →* H := lift q (FreeGroup.lift (fun _ : Unit => X))
  have hk : R m c r d b ≤ p.ker := by
    apply Subgroup.normalClosure_le_normal
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    change p (raw m c r d b) = 1
    rw [raw, map_relation]
    simpa only [Attach.fresh,p,lift_apply_inr,lift_apply_inl,FreeGroup.lift.of] using he
  refine ⟨QuotientGroup.lift _ p hk,rfl,?_⟩
  change p Attach.fresh = X
  simp only [Attach.fresh,p,lift_apply_inr,FreeGroup.lift.of]

theorem agree {f g : Out m c r d b →* H} (hg : f.comp (j m c r d b) = g.comp (j m c r d b))
    (hx : f (newX m c r d b) = g (newX m c r d b)) : f = g := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext hg
  apply FreeGroup.ext_hom
  rintro ⟨⟩
  exact hx
end Forward

namespace Height
variable {R A D : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] (p : R) (k : ℕ) (y : A)

theorem linear_extend (h : A →ₗ[R] D) (z : D) (he : h y = p^k • z) :
    ∃ f : Plus p k y →ₗ[R] D, f.comp (up p k y) = h ∧ f (Z p k y) = z := by
  let g : A × R →ₗ[R] D := h.coprod (LinearMap.id.smulRight z)
  have hg : line p k y ≤ LinearMap.ker g := by
    rw [line,Submodule.span_le,Set.singleton_subset_iff]
    change g (y, -(p^k)) = 0
    simp [g,he]
  refine ⟨(line p k y).liftQ g hg, ?_, ?_⟩
  · ext a
    simp [up, g]
  · simp [Z, g]

theorem linear_agree {f g : Plus p k y →ₗ[R] D}
    (hf : f.comp (up p k y) = g.comp (up p k y)) (hz : f (Z p k y) = g (Z p k y)) :
    f = g := by
  apply LinearMap.ext
  intro w
  obtain ⟨⟨a,t⟩,rfl⟩ := (line p k y).mkQ_surjective w
  have h : (line p k y).mkQ (a,t) = up p k y a + t • Z p k y := by
    rw [up,Z,LinearMap.comp_apply,LinearMap.inl_apply,←map_smul,←map_add]
    simp
  rw [h,map_add,map_add,map_smul,map_smul,hz,← LinearMap.comp_apply,hf]
  rfl
end Height

namespace Aff
variable {G : Type} [Group G] {R A D : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] {m : G} {t : Rˣ}
theorem on_derived (ρ : G →* Aff R A) {b : G} (hb : b ∈ commutator G) :
    ρ b = shift (ρ b).v :=
  ext rfl (Abelianization.commutator_subset_ker (slope.comp ρ) hb)

theorem normalized {x y : Aff R A} {c : ℕ → ℤ} {r : ℕ} {d : ℤ}
    (he : Forward.relation c r d (scale t) y x = 1) :
    x = shift x.v * scale t := by
  have hu := congrArg slope he
  rw [Forward.relation,map_mul,map_mul,map_mul,map_inv,map_inv,map_one] at hu
  have hh : slope x = slope (scale t : Aff R A) := by
    rw [mul_right_comm (slope x),mul_inv_cancel_right, mul_inv_eq_one] at hu
    exact hu
  exact ext (show x.v = x.v + ((1:Rˣ):R) • (0:A) by simp) (by rw [show
    (shift x.v * scale t : Aff R A).u = 1*t from rfl, one_mul]; exact hh)

/-- Universal normalized affine representation, with no hypothesis about the attached group. -/
def Represents (m : G) (t : Rˣ) (ρ : G →* Aff R A) : Prop :=
  ρ m = scale t ∧ ∀ (D : Type) [AddCommGroup D] [Module R D] (q : G →* Aff R D),
    q m = scale t → ∃! f : A →ₗ[R] D, (linear f).comp ρ = q
end Aff
end BK
