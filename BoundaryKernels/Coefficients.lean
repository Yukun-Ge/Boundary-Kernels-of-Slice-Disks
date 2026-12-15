import BoundaryKernels.Representation
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace BK.Aff
open Polynomial
variable {R : Type} [CommRing R]
def specialize (t : Rˣ) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) (t:R)

lemma expand (t : Rˣ) (f : ℤ[X]) :
    specialize t f = poly t f.coeff f.natDegree (f.coeff f.natDegree) := by
  change eval₂ (Int.castRingHom R) (t:R) f = _
  rw [eval₂_eq_sum_range, Finset.sum_range_succ]
  rfl

/-- Integrality and nonzero highest block, including the constant-quotient case. -/
theorem coefficients (t : Rˣ) (p : ℤ[X]) (h1 : p.eval 1 = 1)
    (hdeg : 0 < p.natDegree) {k : ℕ} (hk : 0 < k) :
    ∃ f : ℤ[X], 1 - p^k = (1-X)*f ∧ f.coeff f.natDegree ≠ 0 ∧
      1 - (1-(t:R)) * poly t f.coeff f.natDegree (f.coeff f.natDegree) =
        specialize t p ^ k := by
  have hv : X - C 1 ∣ 1 - p^k := by
    rw [dvd_iff_isRoot,IsRoot]
    simp [h1]
  obtain ⟨g,hg⟩ := hv
  have hf : 1 - p^k = (1-X)*(-g) := by
    rw [hg,map_one,mul_neg,←neg_mul,neg_sub]
  refine ⟨-g,hf,?_,?_⟩
  · rw [coeff_natDegree,leadingCoeff_ne_zero]
    intro hn
    rw [hn,mul_zero,sub_eq_zero] at hf
    have h := congrArg natDegree hf
    rw [natDegree_one,natDegree_pow] at h
    exact (Nat.mul_pos hk hdeg).ne h
  · have h := congrArg (specialize t) hf
    have hx : specialize t X = (t:R) := eval₂_X _ _
    rw [map_sub,map_one,map_pow,map_mul,map_sub,map_one,hx,expand t (-g)] at h
    rw [←h,sub_sub_cancel]

theorem coprime (t : Rˣ) (p : ℤ[X]) (h1 : p.eval 1 = 1) (hdeg : 0 < p.natDegree) :
    IsCoprime (specialize t p) (1-(t:R)) := by
  obtain ⟨f,_,_,h⟩ := coefficients t p h1 hdeg (Nat.zero_lt_one)
  rw [pow_one] at h
  refine ⟨1,poly t f.coeff f.natDegree (f.coeff f.natDegree),?_⟩
  rw [one_mul,←h,mul_comm _ (1-(t:R)),sub_add_cancel]
end BK.Aff
