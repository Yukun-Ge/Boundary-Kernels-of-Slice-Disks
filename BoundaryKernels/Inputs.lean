import BoundaryKernels.Tower
import Mathlib.RingTheory.Finiteness.Nakayama

/-! Algebraic use of the covering-space inputs of Lemma 4.1. -/
namespace BK.Rational
open Aff Height Module Prescribe Polynomial
variable {V A B G : Type} [AddCommGroup V] [AddCommGroup A] [Module L A] [Module L V]

theorem torsion [Module.Finite L A] (h : Function.Surjective fun a : A => ((t:L)-1) • a) :
    Module.IsTorsion L A := by
  let J := Ideal.span ({(t:L)-1} : Set L)
  have hs : (⊤ : Submodule L A) ≤ J • (⊤ : Submodule L A) := by
    intro x _
    obtain ⟨a,rfl⟩ := h x
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ha⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    J _ Module.Finite.fg_top hs
  have hn : r ≠ 0 := by
    intro h0
    obtain ⟨s,e⟩ := Ideal.mem_span_singleton.mp hr
    have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1) e
    change LaurentPolynomial.eval₂ _ _ (r-1) =
      LaurentPolynomial.eval₂ _ _ ((LaurentPolynomial.T 1 - 1)*s) at h'
    simp [h0] at h'
  exact fun x => ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,ha x trivial⟩

section
variable [Module ℚ V] [Module ℚ A] [FiniteDimensional ℚ V] [FiniteDimensional ℚ A]
  {U W Z : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  [AddCommGroup Z] [Module ℚ Z]

/-- The maps are given over Q. Equality of underlying boundary functions
is required. Positivity of the boundary dimension implies a nonzero image. -/
theorem half_input (a : U →ₗ[ℚ] W) (d : W →ₗ[ℚ] V) (j : V →ₗ[ℚ] A) (c : A →ₗ[ℚ] Z)
    (ha : Function.Injective a) (had : LinearMap.range a = LinearMap.ker d)
    (hdj : LinearMap.range d = LinearMap.ker j) (hjc : LinearMap.range j = LinearMap.ker c)
    (hc : Function.Surjective c) (hu : finrank ℚ U = finrank ℚ Z)
    (hw : finrank ℚ W = finrank ℚ A) (I : V →ₗ[L] A) (he : ∀ v, j v = I v)
    (hp : 0 < finrank ℚ V) :
    2 * finrank ℚ (LinearMap.range j) = finrank ℚ V ∧ I ≠ 0 := by
  have h := (half a d j c ha had hdj hjc hc hu hw).2
  refine ⟨h,fun e => ?_⟩
  have hz : j = 0 := LinearMap.ext fun v => (he v).trans (by rw [e];rfl)
  rw [hz,LinearMap.range_zero,finrank_bot] at h
  omega
end

/-- Same family using the surjectivity of t−1 and an annihilator of the whole
boundary module. Nonvanishing can be discharged by half_input. -/
theorem from_augmentation [Group G] [Group B] [Module.Finite L A]
    {m : G} {b : B} {i : B →* G} {I : V →ₗ[L] A}
    {β : B →* Aff L V} {ρ : G →* Aff L A}
    (K : Meridian b) (M : Meridian m) (hβ : Represents b t β) (hρ : Represents m t ρ)
    (hb : i b = m) (hi : ρ.comp i = (linear I).comp β)
    (ht : Function.Surjective fun a : A => ((t:L)-1) • a)
    (hne : I ≠ 0) (D : ℤ[X]) (h1 : IsUnit (D.eval 1)) (hD : ∀ v : V, specialize t D • v = 0) :
    ∃ (a : B) (p : ℤ[X]) (h l : ℕ) (F : ℕ → ℤ[X]),
      a ∈ commutator B ∧ p.eval 1 = 1 ∧ Irreducible (specialize t p) ∧
      Levels I h l ∧ l ≤ h ∧
      (∀ k, h < k → Stage i m (i a) t β ρ I p l k (F k) ∧
        (arrow i m a (F k)).ker = i.ker ∧ Excludes (arrow i m a (F k)) (glue m (i a) (F k) m)) ∧
      ∀ k k', h < k → h < k' → k ≠ k' →
        ¬ StableIso (arrow i m a (F k)) (arrow i m a (F k'))
          (glue m (i a) (F k) m) (glue m (i a) (F k') m) :=
  theorem_1_1 K M hβ hρ hb hi (torsion ht) hne D h1
    (fun v => by rw [←map_smul,hD,map_zero])
end BK.Rational
