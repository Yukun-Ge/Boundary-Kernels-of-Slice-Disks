import BoundaryKernels.Family
import Mathlib.Algebra.Module.Torsion

namespace BK.Height
variable {R B A : Type} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup A] [Module R A]

theorem down (i : B →ₗ[R] A) {m n : ℕ} (hm : m ≤ n) (hn : Reaches i n) :
    Reaches i m := by
  obtain ⟨q,hq,b,hb,ht,x,hx⟩ := hn
  obtain ⟨v,hv⟩ := pow_dvd_pow q hm
  exact ⟨q,hq,b,hb,ht,v • x,by rw [← mul_smul,←hv,hx]⟩

/-- Height zero also covers the empty set of tests. -/
def Value (i : B →ₗ[R] A) (h : ℕ) := ∀ n : ℕ, 0 < n → (Reaches i n ↔ n ≤ h)

theorem attained (i : B →ₗ[R] A) (hb : ∃ N, ∀ n, Reaches i n → n ≤ N) :
    ∃ h, Value i h := by
  classical
  obtain ⟨N,hN⟩ := hb
  by_cases h : Reaches i 0
  · refine ⟨Nat.findGreatest (Reaches i) N,fun n _ =>
      ⟨fun hn => Nat.le_findGreatest (hN n hn) hn,fun hn =>
        down i hn (Nat.findGreatest_spec (Nat.zero_le _) h)⟩⟩
  · exact ⟨0,fun n hn => ⟨fun H => (h (down i (Nat.zero_le _) H)).elim,
      fun H => (not_le_of_gt hn H).elim⟩⟩

theorem common [Module.Finite R A] [Nontrivial R] (ht : Module.IsTorsion R A) :
    ∃ r : R, r ≠ 0 ∧ ∀ a : A, r • a = 0 := by
  obtain ⟨r,hr,hr'⟩ := Set.nonempty_iff_ne_empty.mpr
    (Submodule.annihilator_top_inter_nonZeroDivisors ht)
  exact ⟨r, nonZeroDivisors.ne_zero hr',fun a => Submodule.mem_annihilator.mp hr a trivial⟩

variable  [IsBezout R] [WfDvdMonoid R]

/-- A uniform bound for all primes, proved directly by factoring the annihilator. -/
theorem bound (A : Type) [AddCommGroup A] [Module R A] (r : R) (hr : r ≠ 0) :
    ∃ N : ℕ, ∀ q : R, Irreducible q → ∀ (a : A) (n : ℕ),
      r • a = 0 → q^(n+1) • a = 0 → q^n • a ≠ 0 → n ≤ N := by
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hr rfl).elim
  | unit u hu =>
    refine ⟨0,fun q _ a n ha _ hn => ?_⟩
    exact (hn (by rw [hu.smul_eq_zero.mp ha,smul_zero])).elim
  | mul r p hr' hp ih =>
    obtain ⟨N,hN⟩ := ih hr'
    refine ⟨N+1,fun q hq a n ha he hn => ?_⟩
    rw [mul_smul] at ha
    rcases hp.isCoprime_or_dvd q with h|⟨v,hv⟩
    · obtain ⟨s,t,hst⟩ := h.pow_right (n := n+1)
      have hz : r • a = 0 := by
        rw [← one_smul R (r • a), ←hst,add_smul,mul_smul,mul_smul,ha,
          smul_comm (q^(n+1)) r,he,smul_zero,smul_zero,smul_zero,add_zero]
      exact Nat.le_succ_of_le (hN q hq a n hz he hn)
    · cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
        apply Nat.succ_le_succ
        apply hN q hq (q • a)
        · rw [hv,mul_comm,mul_smul,smul_comm r v,smul_comm r p,ha,smul_zero]
        · rw [←mul_smul,←pow_succ]; exact he
        · rw [←mul_smul,←pow_succ]; exact hn

theorem height_exists [Nontrivial R] [Module.Finite R A] (i : B →ₗ[R] A) (ht : Module.IsTorsion R A) :
    ∃ h, Value i h := by
  obtain ⟨r,hr,ha⟩ := common ht
  obtain ⟨N,hN⟩ := bound A r hr
  apply attained
  refine ⟨N,?_⟩
  rintro n ⟨q,hq,b,hb,hy,a,h⟩
  exact hN q hq a n (ha a) (by rw [pow_succ',mul_smul,←h,hy]) (by rw [←h]; exact hb)

omit [IsBezout R] in
theorem socle (i : B →ₗ[R] A) (r : R) (hr : r ≠ 0) (b : B) (hb : i b ≠ 0)
    (ha : r • i b = 0) : ∃ p : R, Irreducible p ∧ ∃ a, i a ≠ 0 ∧ p • i a = 0 := by
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hr rfl).elim
  | unit u hu => exact (hb (hu.smul_eq_zero.mp ha)).elim
  | mul r p hr' hp ih =>
    by_cases hz : r • i b = 0
    · exact ih hr' hz
    exact ⟨p,hp,r • b,by rw [map_smul]; exact hz,by rw [map_smul,←mul_smul]; exact ha⟩
end BK.Height
