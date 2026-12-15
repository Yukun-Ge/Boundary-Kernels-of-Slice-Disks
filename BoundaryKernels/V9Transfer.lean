import BoundaryKernels.V9Integral
import BoundaryKernels.V9Laurent

/-! Compare the two universal properties. An equality after rationalization is
reflected by the integral model after multiplying by a nonzero integer. -/
noncomputable section
namespace BK.V9
open Aff Prescribe Rational

variable {R : Type} [CommRing R] [Algebra R L] {G U A : Type} [Group G] {m : G} [AddCommGroup U] [Module R U]
  [AddCommGroup A] [Module L A] [Module R A] [IsScalarTower R L A]
  {α : G →* Aff R U} {ρ : G →* Aff L A}

theorem compare_models (den : Submonoid R) [IsLocalization den L]
    (int_den : ∀ r : den, ∃ k : ℤ, k ≠ 0 ∧ r.val = (k:R))
    {s : Rˣ} (es : unitMap L s = t) (M : Meridian m)
    (hα : Represents m s α) (hρ : Represents m t ρ) :
    ∃ θ : U →ₗ[R] A, (∀ g, θ (α g).v = (ρ g).v) ∧
      ∀ x y : U, θ x = θ y → ∃ k : ℤ, k ≠ 0 ∧ (k:R) • x = (k:R) • y := by
  have e : ρ m = scale (unitMap L ((slope.comp α) m)) := by
    rw [MonoidHom.comp_apply,hα.1,hρ.1,← es]
    rfl
  let r := recover L M (slope.comp α) ρ e
  have hr : r m = scale s := by
    apply Aff.ext
    · change (ρ m).v = 0
      rw [hρ.1];rfl
    · change (α m).u = s
      rw [hα.1];rfl
  obtain ⟨θ,hθ,_⟩ := hα.2 A r hr
  have eq (g : G) : θ (α g).v = (ρ g).v :=
    congrArg (fun f : G →* Aff R A => (f g).v) hθ
  refine ⟨θ,eq,?_⟩
  let D := LocalizedModule den U
  let loc : U →ₗ[R] D := LocalizedModule.mkLinearMap den U
  letI md : Module L D := IsLocalizedModule.module (A := L) den loc
  letI : SMul L D := md.toSMul
  letI : IsScalarTower R L D := IsLocalizedModule.isScalarTower_module (A := L) den loc
  let q := (changeRing L loc).comp α
  have hq : q m = scale t := by
    dsimp only [q]
    rw [MonoidHom.comp_apply,hα.1,change_scale,es]
  obtain ⟨η,hη,_⟩ := hρ.2 D q hq
  have fac : (η.restrictScalars R).comp θ = loc := by
    apply hα.ext
    intro g
    change η (θ (α g).v) = loc (α g).v
    rw [eq]
    exact congrArg (fun f : G →* Aff L D => (f g).v) hη
  intro x y xy
  have el : loc x = loc y := by rw [← fac,LinearMap.comp_apply,LinearMap.comp_apply,xy]
  obtain ⟨a,he⟩ := (IsLocalizedModule.eq_iff_exists den loc).mp el
  obtain ⟨k,hk,ek⟩ := int_den a
  change a.val • x = a.val • y at he
  rw [ek] at he
  exact ⟨k,hk,he⟩

/-- Transfer principal purity across a map with integer-torsion kernel.
The two clearing hypotheses refer to the ambient module and the boundary. -/
theorem transfer {P : Submodule R U} {W : Submodule L A} (clearR : ∀ f : L, ∃ d : ℤ, d ≠ 0 ∧ ∃ q : R, f * (d:L) = algebraMap R L q)
    (pureP : Principal P)
    (θ : U →ₗ[R] A) (reflects : ∀ x y : U, θ x = θ y →
      ∃ k : ℤ, k ≠ 0 ∧ (k:R) • x = (k:R) • y)
    (image : ∀ x ∈ P, θ x ∈ W)
    (clearW : ∀ v ∈ W, ∃ d : ℤ, d ≠ 0 ∧ ∃ x ∈ P, θ x = (d:L) • v)
    (clearA : ∀ a : A, ∃ e : ℤ, e ≠ 0 ∧ ∃ y, θ y = (e:L) • a) :
    Principal W := by
  intro f v hv a ha
  obtain ⟨c,hc,r,hr⟩ := clearR f
  obtain ⟨d,hd,x,hx,ex⟩ := clearW v hv
  obtain ⟨e,he,y,ey⟩ := clearA a
  have mul (q : R) (u : U) : θ (q • u) = algebraMap R L q • θ u := by
    rw [map_smul,IsScalarTower.algebraMap_smul]
  have eq : θ (((c:R)*e) • x) = θ (r • ((d:R) • y)) := by
    rw [mul,mul,mul,map_mul,map_intCast,map_intCast,map_intCast,ex,ey,← hr,ha,
      ← mul_smul,← mul_smul,← mul_smul,← mul_smul]
    congr 1
    ring
  obtain ⟨k,hk,ek⟩ := reflects _ _ eq
  rw [smul_comm (k:R) r] at ek
  obtain ⟨w,hw,ew⟩ := pureP r _ (P.smul_mem _ (P.smul_mem _ hx)) _ ek
  have uw := (nonzero_cast k hk).mul ((nonzero_cast e he).mul (nonzero_cast d hd))
  obtain ⟨u,hu⟩ := (uw.smul_bijective (β := W)).surjective ⟨θ w,image w hw⟩
  have huv : ((k:L) * (e*d)) • u.val = θ w := congrArg Subtype.val hu
  refine ⟨u,u.property,((nonzero_cast c hc).mul uw).smul_left_cancel.mp ?_⟩
  have h := congrArg θ ew
  rw [mul,mul,mul,map_mul,map_intCast,map_intCast,map_intCast,ex,← hr,← huv] at h
  simp only [← mul_smul] at h ⊢
  convert h using 2 <;> ring

end BK.V9
