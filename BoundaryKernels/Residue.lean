import BoundaryKernels.Filling
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Finiteness.Quotient

/-! Reduction of a finite type domain over the integers to a finite field, with
one prescribed nonzero element surviving. -/
namespace BK.Filling
theorem jac : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases hz : I = ⊥
  · subst I
    apply bot_unique
    intro x hx
    have h := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx x)
    have p := mul_self_nonneg x
    have e : x*x = 0 := by omega
    exact mul_self_eq_zero.mp e
  · letI := hI.isMaximal hz
    exact Ideal.jacobson_eq_self_of_isMaximal

attribute [local instance] jac

theorem size (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  letI := finite_of_finite_type_of_isJacobsonRing ℤ K
  have h : ¬ Function.Injective (algebraMap ℤ K) := by
    intro h
    have e := isField_of_isIntegral_of_isField h (Field.toIsField K)
    obtain ⟨z,hz⟩ := e.mul_inv_cancel (show (2:ℤ) ≠ 0 by decide)
    omega
  rw [injective_iff_map_eq_zero] at h
  push_neg at h
  obtain ⟨a,ha,hn⟩ := h
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,?_⟩
  change a • x = 0
  rw [←Int.cast_smul_eq_zsmul K,smul_eq_mul,show (a:K) = 0 by simpa using ha,zero_mul]

theorem residual {A : Type} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
    (a : A) (ha : a ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (f : A →+* K), f a ≠ 0 := by
  have j : IsJacobsonRing A := isJacobsonRing_of_finiteType (A:=ℤ)
  have h : a ∉ (⊥ : Ideal A).jacobson := by
    rw [j.out (Ideal.bot_prime : (⊥ : Ideal A).IsPrime).isRadical]
    exact ha
  rw [Ideal.jacobson,Ideal.mem_sInf] at h
  push_neg at h
  obtain ⟨I,⟨_,hI⟩,hi⟩ := h
  letI := Ideal.Quotient.field I
  letI := Algebra.FiniteType.quotient ℤ I
  exact ⟨A ⧸ I,inferInstance,size _,Ideal.Quotient.mk I,fun e => hi (Ideal.Quotient.eq_zero_iff_mem.mp e)⟩
end BK.Filling
