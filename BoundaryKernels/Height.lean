import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas

/-!
Section 4, the one-relation module. R may be any Bézout domain.
The input y is the nonzero p-torsion element on the right of p^k Z = y,
so in the paper y here denotes (1-t)y there. We use divisibility at each
threshold, avoiding any unchecked assumption of a maximum.
-/
namespace BK.Height
variable {R B A D : Type} [CommRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D]

def Reaches (i : B →ₗ[R] A) (n : ℕ) : Prop :=
  ∃ q : R, Irreducible q ∧ ∃ b : B, i b ≠ 0 ∧ q • i b = 0 ∧
    ∃ a : A, i b = q ^ n • a

def Exact (i : B →ₗ[R] A) (h : ℕ) : Prop := ∀ n, Reaches i n ↔ n ≤ h

/-- Local summands cannot change the test. A linear left inverse suffices. -/
theorem split (i : B →ₗ[R] A) (j : A →ₗ[R] D) (r : D →ₗ[R] A)
    (hr : Function.LeftInverse r j) (n : ℕ) :
    Reaches (j.comp i) n ↔ Reaches i n := by
  simp only [Reaches, LinearMap.comp_apply]
  constructor
  · rintro ⟨q,hq,b,hb,ht,d,hd⟩
    refine ⟨q,hq,b,fun he => hb (by rw [he,map_zero]),?_,r d,?_⟩
    · simpa only [map_smul, hr _, map_zero] using congrArg r ht
    · simpa only [map_smul, hr _] using congrArg r hd
  · rintro ⟨q,hq,b,hb,ht,d,hd⟩
    refine ⟨q,hq,b,fun he => hb (hr.injective (he.trans (map_zero j).symm)),?_,j d,?_⟩
    · rw [← map_smul, ht, map_zero]
    · rw [← map_smul, ← hd]

variable (p : R) (k : ℕ) (y : A)

def line : Submodule R (A × R) := Submodule.span R {(y, -(p ^ k))}
abbrev Plus := (A × R) ⧸ line p k y
def up : A →ₗ[R] Plus p k y := (line p k y).mkQ.comp (LinearMap.inl R A R)
def Z : Plus p k y := (line p k y).mkQ (0,1)

theorem equation : up p k y y = p ^ k • Z p k y := by
  rw [up, Z, LinearMap.comp_apply, LinearMap.inl_apply, ← map_smul,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  apply Submodule.subset_span
  simp [Prod.ext_iff]

variable [IsDomain R]

theorem injective (hp : p ≠ 0) : Function.Injective (up p k y) := by
  intro a b he
  change (Submodule.Quotient.mk (a, (0:R)) : Plus p k y) =
    Submodule.Quotient.mk (b, (0:R)) at he
  rw [Submodule.Quotient.eq, line, Submodule.mem_span_singleton] at he
  obtain ⟨t,ht⟩ := he
  have h : t = 0 := by
    have h2 := congrArg Prod.snd ht
    simpa [hp] using h2
  subst t
  rw [zero_smul] at ht
  exact sub_eq_zero.mp (congrArg Prod.fst ht.symm)

lemma factor (hp : p ≠ 0) {q t r : R} {n : ℕ} (hn : k < n)
    (hd : p ∣ q) (h : t * p ^ k = q ^ n * r) : p ∣ t := by
  obtain ⟨a,ha⟩ := (pow_dvd_pow p (Nat.succ_le_of_lt hn)).trans (pow_dvd_pow_of_dvd hd n)
  refine ⟨a*r, mul_right_cancel₀ (pow_ne_zero k hp) ?_⟩
  rw [h, ha, pow_succ]
  ac_rfl

variable [IsBezout R]

/-- At thresholds above k, every old element divisible upstairs was
already divisible downstairs. This includes primes not associated to p. -/
theorem descend (hp : Irreducible p) (hy : p • y = 0)
    {n : ℕ} (hn : k < n) (q : R) (a : A) (x : Plus p k y)
    (he : up p k y a = q ^ n • x) : ∃ b, a = q ^ n • b := by
  obtain ⟨⟨b,r⟩,rfl⟩ := (line p k y).mkQ_surjective x
  rw [up, LinearMap.comp_apply, LinearMap.inl_apply, ← map_smul,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    line, Submodule.mem_span_singleton] at he
  obtain ⟨t,ht⟩ := he
  have h₁ : a - q ^ n • b = t • y := congrArg Prod.fst ht.symm
  have h₂ : t * p ^ k = q ^ n * r := by
    simpa only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mul_neg, zero_sub,
      neg_inj] using congrArg Prod.snd ht
  rw [sub_eq_iff_eq_add] at h₁
  rcases hp.isCoprime_or_dvd q with hcop|hd
  · have hv : q ^ n ∣ t * p ^ k := ⟨r, h₂⟩
    obtain ⟨v,hv'⟩ := hcop.symm.pow.dvd_of_dvd_mul_right hv
    exact ⟨v • y + b, by rw [h₁,hv',mul_smul,smul_add]⟩
  · obtain ⟨v,hv⟩ := factor p k hp.ne_zero hn hd h₂
    exact ⟨b, by rw [h₁,hv,mul_comm p v,mul_smul,hy,smul_zero,zero_add]⟩

variable (i : B →ₗ[R] A) (b : B)

/-- Proposition 4.3 as an equivalence at every threshold. -/
theorem threshold (hp : Irreducible p) (hy : p • i b = 0) (hb : i b ≠ 0) (n : ℕ) :
    Reaches ((up p k (i b)).comp i) n ↔ n ≤ k ∨ Reaches i n := by
  let u := up p k (i b)
  have hu : Function.Injective u := injective p k (i b) hp.ne_zero
  have keep : ∀ a, i a ≠ 0 → u (i a) ≠ 0 :=
    fun a ha h => ha (hu (h.trans (map_zero u).symm))
  constructor
  · rintro ⟨q,hq,d,hd,ht,x,hx⟩
    rcases le_or_gt n k with h|h
    · exact Or.inl h
    right
    refine ⟨q,hq,d,?_,?_,descend p k (i b) hp hy h q (i d) x hx⟩
    · exact fun h0 => hd (by rw [LinearMap.comp_apply,h0,map_zero])
    · apply hu
      rw [map_smul, map_zero]
      exact ht
  · rintro (h|⟨q,hq,d,hd,ht,x,hx⟩)
    · obtain ⟨v,hv⟩ := pow_dvd_pow p h
      refine ⟨p,hp,b,keep b hb,?_,v • Z p k (i b),?_⟩
      · rw [LinearMap.comp_apply, ← map_smul, hy, map_zero]
      · rw [LinearMap.comp_apply,equation,← mul_smul,← hv]
    · refine ⟨q,hq,d,keep d hd,?_,u x,?_⟩
      · rw [LinearMap.comp_apply, ← map_smul, ht, map_zero]
      · exact (congrArg u hx).trans (map_smul u _ _)

theorem exact_max (hp : Irreducible p) (hy : p • i b = 0) (hb : i b ≠ 0)
    {h : ℕ} (hi : Exact i h) :
    Exact ((up p k (i b)).comp i) (max k h) := by
  intro n
  rw [threshold p k i b hp hy hb, hi n, le_max_iff]

end BK.Height
