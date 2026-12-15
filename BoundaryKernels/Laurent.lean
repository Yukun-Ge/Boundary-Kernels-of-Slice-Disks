import BoundaryKernels.Stable
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section
namespace BK.Rational
open Polynomial LaurentPolynomial Aff
abbrev L := LaurentPolynomial ℚ

/-- The Laurent PID is obtained by localization at X. -/
theorem pid : IsPrincipalIdealRing L := by
  constructor
  intro I
  let φ := algebraMap ℚ[X] L
  obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal (I.comap φ)).principal
  change I.comap φ = Ideal.span {a} at ha
  refine ⟨φ a,?_⟩
  have e : Ideal.map φ (I.comap φ) = I :=
    IsLocalization.map_comap (Submonoid.powers (X:ℚ[X])) L I
  rw [ha,Ideal.map_span,Set.image_singleton] at e
  exact e.symm

attribute [local instance] pid

def t : Lˣ := ⟨T 1,T (-1),by rw [←T_add];norm_num,by rw [←T_add];norm_num⟩
def reverse : L ≃+* L := LaurentPolynomial.invert.toRingEquiv
theorem reverses : reverse (t:L) = (↑t⁻¹:L) := invert_T 1

theorem scalar : specialize t = (algebraMap ℚ[X] L).comp (mapRingHom (Int.castRingHom ℚ)) := by
  apply Polynomial.ringHom_ext
  · intro a
    change eval₂ (Int.castRingHom L) (t:L) (Polynomial.C a) =
      algebraMap ℚ[X] L ((Polynomial.C a).map (Int.castRingHom ℚ))
    rw [Polynomial.eval₂_C,map_C,algebraMap_eq_toLaurent,toLaurent_C]
    simp
  · change eval₂ (Int.castRingHom L) (t:L) X =
      algebraMap ℚ[X] L (X.map (Int.castRingHom ℚ))
    rw [eval₂_X,map_X,algebraMap_eq_toLaurent,toLaurent_X];rfl

theorem local_prime (p : ℚ[X]) (hp : Prime p) (hu : ¬ IsUnit (algebraMap ℚ[X] L p)) :
    Prime (algebraMap ℚ[X] L p) := by
  let S := Submonoid.powers (X:ℚ[X])
  have hz : algebraMap ℚ[X] L p ≠ 0 := by
    rw [algebraMap_eq_toLaurent,toLaurent_ne_zero]; exact hp.ne_zero
  have dis : Disjoint (S : Set ℚ[X]) (Ideal.span {p} : Ideal ℚ[X]) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    have he := map_dvd (algebraMap ℚ[X] L) (Ideal.mem_span_singleton.mp ha')
    exact hu (isUnit_of_dvd_unit he (IsLocalization.map_units L (⟨a,ha⟩ : S)))
  have h := IsLocalization.isPrime_of_isPrime_disjoint S L (Ideal.span {p})
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) dis
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_prime hz] at h
  exact h

theorem factor (q : L) (hq : Irreducible q) (D : ℤ[X]) (hD : IsUnit (D.eval 1))
    (hd : q ∣ specialize t D) :
    ∃ f : ℤ[X], Irreducible f ∧ IsUnit (f.eval 1) ∧ q ∣ specialize t f := by
  induction D using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hD
  | unit a ha => exact (hq.not_isUnit (isUnit_of_dvd_unit hd (ha.map _))).elim
  | mul a p _ hp ih =>
    rw [eval_mul] at hD
    rw [map_mul] at hd
    rcases hq.prime.dvd_or_dvd hd with h|h
    · exact ⟨p,hp,isUnit_of_dvd_unit (dvd_mul_right _ _) hD,h⟩
    · exact ih (isUnit_of_dvd_unit (dvd_mul_left _ _) hD) h

/-- Pick a normalized integral polynomial for the Laurent prime working on the image. -/
theorem integral (q : L) (hq : Irreducible q) (D : ℤ[X]) (hD : IsUnit (D.eval 1))
    (hd : q ∣ specialize t D) :
    ∃ p : ℤ[X], p.eval 1 = 1 ∧ 0 < p.natDegree ∧ Irreducible (specialize t p) ∧
      q ∣ specialize t p := by
  obtain ⟨f,hf,hu,he⟩ := factor q hq D hD hd
  have hp : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro a ha
    obtain ⟨g,hg⟩ := ha
    rw [hg,eval_mul,eval_C] at hu
    exact isUnit_of_dvd_unit (dvd_mul_right _ _) hu
  have hn : ¬ IsUnit (specialize t f) := fun h => hq.not_isUnit (isUnit_of_dvd_unit he h)
  have hl : Irreducible (specialize t f) := by
    rw [scalar] at hn ⊢
    exact (local_prime _ ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hf).prime hn).irreducible
  have deg : 0 < f.natDegree := by
    by_contra! h
    obtain ⟨a,ha⟩ : ∃ a, f = Polynomial.C a := ⟨_,eq_C_of_natDegree_eq_zero (by omega)⟩
    rw [ha,eval_C] at hu
    exact hf.not_isUnit (ha ▸ hu.map Polynomial.C : IsUnit f)
  rcases Int.isUnit_iff.mp hu with h|h
  · exact ⟨f,h,deg,hl,he⟩
  · refine ⟨-f,by simp [h],by simpa using deg,?_,by simpa using he⟩
    rw [map_neg,←neg_one_mul]
    exact (irreducible_isUnit_mul (isUnit_one.neg)).mpr hl
end BK.Rational
