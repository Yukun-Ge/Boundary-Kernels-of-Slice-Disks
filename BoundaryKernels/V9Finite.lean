import BoundaryKernels.Residue
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Index

/-! Finite separation for modules over a finite type integer algebra.
We use a maximal ideal over the annihilator, then the Krull intersection theorem. -/
namespace BK.V9

theorem finite_separation {R C : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    [AddCommGroup C] [Module R C] [Module.Finite R C] {c : C} (hc : c ≠ 0) :
    ∃ J : Ideal R, Finite (R ⧸ J) ∧ Finite (C ⧸ (J • ⊤ : Submodule R C)) ∧
      c ∉ (J • ⊤ : Submodule R C) := by
  letI := Algebra.FiniteType.isNoetherianRing ℤ R
  let K : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R C c)
  have proper : K ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one K).mpr
    intro h
    exact hc ((one_smul R c).symm.trans (show (1:R) • c = 0 from h))
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal K proper
  have ex : ∃ n : ℕ, c ∉ (m^n • ⊤ : Submodule R C) := by
    by_contra! h
    obtain ⟨r,hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m c).mp
      ((Submodule.mem_iInf _).mpr h)
    have hd : 1 - r.val ∈ K := by
      change (1 - r.val) • c = 0
      rw [sub_smul,one_smul,hr,sub_self]
    exact (Ideal.ne_top_iff_one m).mp hm.ne_top
      (by simpa using m.add_mem (le hd) r.property)
  obtain ⟨n,hn⟩ := ex
  letI := Ideal.Quotient.field m
  letI := Algebra.FiniteType.quotient ℤ m
  letI := Filling.size (R ⧸ m)
  letI := Ideal.finite_quotient_pow (IsNoetherian.noetherian m) n
  exact ⟨m^n,inferInstance,Submodule.finite_quotient_smul (m^n)
    (IsNoetherian.noetherian (⊤ : Submodule R C)),hn⟩

end BK.V9
