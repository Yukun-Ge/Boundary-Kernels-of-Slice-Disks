import BoundaryKernels.EndSquare

/-! Physical coordinates of the arch in the flat part of the chart. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Tubular
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))
variable (e i : Bool)

include j in
lemma horizontal {ρ x : ℝ} (hr : 0 < ρ) (le : ρ ≤ d) (h : R d ≤ x ∧ x ≤ 2) :
    centreX e - d ≤ stretch ρ (s e*x) ∧ stretch ρ (s e*x) ≤ centreX e + d := by
  obtain ⟨l,u⟩ := interval j
  have hi := increasing hr
  unfold stretch
  cases e
  · have h1 := hi.monotone (neg_le_neg h.1)
    have h2 := hi.monotone (neg_le_neg h.2)
    rw [fixed (show -R d ∈ Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)] at h1
    have k := (abs_lt.mp (near_pin hr (-2))).1
    norm_num [Tubular.pin] at k
    simp only [s,centreX,Bool.false_eq_true,if_false,neg_one_mul]
    unfold R at h1
    constructor <;> linarith
  · have h1 := hi.monotone h.1
    have h2 := hi.monotone h.2
    rw [fixed (show R d ∈ Icc (-1:ℝ) 1 from ⟨by linarith,u.le⟩)] at h1
    have k := (abs_lt.mp (near_pin hr 2)).2
    norm_num [Tubular.pin] at k
    simp only [s,centreX,if_true,one_mul]
    unfold R at h1
    constructor <;> linarith

lemma tip_outer (H : Controlled d a) : outer e (tip a e).val := by
  obtain ⟨ρ,hr,le,h⟩ := H.2
  have z : 2*s e ≤ -R d ∨ R d ≤ 2*s e := by
    have u : R d < 1 := by unfold R;linarith
    cases e
    · left;change 2*(-1:ℝ) ≤ _;linarith
    · right;change _ ≤ 2*(1:ℝ);linarith
  rw [tip_eq,h _ _ z]
  have m := increasing hr (show (-2:ℝ) < -1 by norm_num)
  have n := increasing hr (show (1:ℝ) < 2 by norm_num)
  rw [tn] at m
  rw [tp] at n
  cases e <;> norm_num [outer,s,centreX,stretch] <;> linarith

lemma arch_ok (H : Controlled d a) (t : I) :
    Square d e (arch j a e i H t).val ∧
    ((t:ℝ) ≠ 0 → (t:ℝ) ≠ 1 → above i (arch j a e i H t).val) := by
  change Square d e (a.q (bow d e i t)) ∧
    ((t:ℝ) ≠ 0 → (t:ℝ) ≠ 1 → above i (a.q (bow d e i t)))
  obtain ⟨ρ,hr,le,h⟩ := H.2
  have z : s e * runX d t ≤ -R d ∨ R d ≤ s e * runX d t := by
    cases e <;> simp [s,(xrange j t).1]
  obtain ⟨l,u⟩ := yrange t
  have y : s i * rise t ∈ Icc (-1:ℝ) 1 := by
    cases i <;> simp [s] <;> constructor <;> linarith
  unfold bow
  rw [h _ _ z,reduce,fixed y]
  refine ⟨⟨horizontal j e hr le (xrange j t),?_,rfl⟩,?_⟩
  · change -d ≤ ρ/3*(s i * rise t) ∧ ρ/3*(s i * rise t) ≤ d
    constructor <;> linarith [mul_le_mul_of_nonneg_left y.1 hr.le,mul_le_mul_of_nonneg_left y.2 hr.le]
  · intro a b
    change 0 < s i * (ρ/3 * (s i * rise t))
    rw [mul_left_comm,← mul_assoc (s i),ss,one_mul]
    exact mul_pos (by positivity) (positive_rise a b)

include j in
lemma tip_square (H : Controlled d a) : Square d e (tip a e).val := by
  have h := (arch_ok j a e false H 1).1
  rw [Path.target] at h
  exact h

end BK.Geo.Split.Ends
