import BoundaryKernels.Tower
import BoundaryKernels.Triangle
import BoundaryKernels.Unbounded
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.ZMod.Basic

/-! Explicit finite images for the trefoil. Here l is an auxiliary group
element of exponent zero. It need not be the preferred longitude. -/
namespace BK.Square.Modular
open Matrix Filling Prescribe
abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
variable (K : Type) [CommRing K]

def M : (Mat K)ˣ :=
  ⟨!![1,1;0,1],!![1,-1;0,1],by simp [mul_fin_two,one_fin_two],
    by simp [mul_fin_two,one_fin_two]⟩
def N : (Mat K)ˣ :=
  ⟨!![1,0;-1,1],!![1,0;1,1],by simp [mul_fin_two,one_fin_two],
    by simp [mul_fin_two,one_fin_two]⟩

theorem braid : M K * N K * M K = N K * M K * N K := by
  apply Units.ext
  simp [Units.val_mul,M,N,mul_fin_two]

theorem sixth : (M K * N K)^6 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_mul]
  simp [M,N,show 6 = 3+3 from rfl,pow_add,pow_succ,mul_fin_two,one_fin_two]

theorem upper (k : ℕ) : (↑(M K ^ k):Mat K) = !![1,(k:K);0,1] := by
  induction k with
  | zero => simp [one_fin_two]
  | succ k h =>
    rw [pow_succ,Units.val_mul,h]
    simp [M,mul_fin_two,add_comm]

def l : T := (μ*ν)^6*(μ^12)⁻¹

theorem zero : l ∈ derivedSeries T 1 := by
  apply Rational.comm meridian
  change exp l = 1
  rw [l,map_mul,map_inv,map_pow,map_pow,map_mul,exp_m]
  have hv : exp ν = Multiplicative.ofAdd (1:ℤ) := by simp [exp]
  rw [hv,←pow_two,←pow_mul]
  exact mul_inv_cancel _

theorem finite_fillings : FiniteFillings μ l := by
  intro b
  let n := 12*b.factorial-1
  have hb := Nat.factorial_pos b
  haveI : Fact (1 < n) := ⟨by dsimp [n];omega⟩
  haveI : NeZero n := ⟨by dsimp [n];omega⟩
  let A := ZMod n
  let q := rep (M A) (N A) (braid A)
  have power : M A ^ n = 1 := by
    apply Units.ext
    rw [upper,show (n:A) = 0 from ZMod.natCast_self n,Units.val_one,one_fin_two]
  have he : q (μ * l ^ b.factorial) = 1 := by
    rw [l,map_mul,map_pow,map_mul,map_inv,map_pow,map_pow,map_mul]
    simp only [q,rep_mu,rep_nu,sixth,one_mul,inv_pow,←pow_mul]
    rw [show 12*b.factorial = n+1 by dsimp [n]; omega,pow_succ,power,one_mul,mul_inv_cancel]
  have hn : q.rangeRestrict μ ≠ 1 := by
    intro h
    have h1 : q μ = 1 := congrArg Subtype.val h
    rw [show q μ = M A from rep_mu _ _ _] at h1
    have e : (1:A) = 0 := congrArg (fun x : (Mat A)ˣ => x.val 0 1) h1
    exact one_ne_zero e
  letI : Nontrivial q.range := ⟨q.rangeRestrict μ,1,hn⟩
  exact ⟨_,q.range,inferInstance,inferInstance,inferInstance,q.rangeRestrict,
    q.rangeRestrict_surjective,Subtype.ext he,rfl⟩

theorem unbounded_T : Unbounded T := unbounded meridian zero finite_fillings

/-- Infinite family in the square group model. No surgery representation
or unbounded-quotient input is left. -/
theorem infinite (d : ℕ) (hd : 2 ≤ d) (b : ℕ) :
    ∃ (r : ℕ → ℕ) (w : ℕ → Word (Co T)),
      StrictMono r ∧ (∀ n, b < r n) ∧ (∀ n, Prescribe.Member old μ d (r n) (w n)) ∧
      (∀ n k, n ≠ k → ∀ x y, ¬ StableIso (arrow old μ (w n)) (arrow old μ (w k)) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Function.Surjective f →
        ∀ x y, ¬ StableIso (arrow old μ (w n)) f x y) := by
  letI := trefoil_fg
  exact theorem_1_3 old old_onto meridian unbounded_T d hd b
end BK.Square.Modular
