import BoundaryKernels.QuadHeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A flat cutoff, an increasing ramp and a time parameter with constant collars. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Real
lemma glue_mono : Monotone expNegInvGlue := by
  intro x y e
  by_cases h : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact expNegInvGlue.nonneg _
  have l := lt_of_not_ge h
  simp only [expNegInvGlue,if_neg h,if_neg (not_le_of_gt (l.trans_le e))]
  exact exp_le_exp.mpr (neg_le_neg (inv_anti₀ l e))

lemma transition_mono : Monotone smoothTransition := by
  intro x y e
  rw [smoothTransition,smoothTransition,div_le_div_iff₀
    (smoothTransition.pos_denom _) (smoothTransition.pos_denom _)]
  linarith [mul_le_mul (glue_mono e) (glue_mono (sub_le_sub_left e 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)]

lemma increasing_slope {f : ℝ → ℝ} (m : Monotone f) {x : ℝ}
    (h : DifferentiableAt ℝ f x) : 0 ≤ deriv f x := by
  apply ge_of_tendsto h.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have u : 0 < t := ht
  exact mul_nonneg (inv_nonneg.mpr u.le) (sub_nonneg.mpr (m (le_add_of_nonneg_right u.le)))

def ramp (r : ℝ) := r * smoothTransition (2*r)
lemma ramps : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
lemma off {r : ℝ} (e : r ≤ 0) : ramp r = 0 := by
  simp [ramp,smoothTransition.zero_of_nonpos (show 2*r ≤ 0 by linarith)]
lemma on {r : ℝ} (e : 1/2 ≤ r) : ramp r = r := by
  simp [ramp,smoothTransition.one_of_one_le (show 1 ≤ 2*r by linarith)]
lemma live {r : ℝ} (e : 0 < r) : 0 < ramp r :=
  mul_pos e (smoothTransition.pos_of_pos (by positivity))
lemma rn (r : ℝ) : 0 ≤ ramp r := by
  rcases le_or_gt r 0 with u|u
  · exact (off u).ge
  · exact (live u).le
lemma ramp_lt {r s : ℝ} (e : r < s) (h : 0 < s) : ramp r < ramp s := by
  rcases le_or_gt r 0 with a|a
  · rw [off a];exact live h
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg e
    (transition_mono (by linarith : 2*r ≤ 2*s))
    (smoothTransition.pos_of_pos (by positivity)) h.le
lemma rm : Monotone ramp := by
  intro x y h
  rcases le_or_gt y 0 with e|e
  · rw [off e,off (h.trans e)]
  · rcases h.eq_or_lt with rfl|b
    · exact le_rfl
    exact (ramp_lt b e).le

lemma dr {r : ℝ} (h : 0 < r) : 0 < deriv ramp r := by
  let f := fun s : ℝ => smoothTransition (2*s)
  have m : Monotone f := fun _ _ e => transition_mono (mul_le_mul_of_nonneg_left e (by norm_num))
  have u : ContDiff ℝ ∞ f := smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have a := u.differentiable (by simp) r
  have k : HasDerivAt ramp (1 * f r + r * deriv f r) r :=
    (hasDerivAt_id' r).mul a.hasDerivAt
  rw [k.deriv,one_mul]
  exact add_pos_of_pos_of_nonneg (smoothTransition.pos_of_pos (by positivity))
    (mul_nonneg h.le (increasing_slope m a))

def u (t : ℝ) := ramp (2-ramp (3-4*t))
lemma us : ContDiff ℝ ∞ u := ramps.comp
  (contDiff_const.sub (ramps.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
lemma um : Monotone u := by
  intro s t v
  exact rm (sub_le_sub_left (rm (by linarith : 3-4*t ≤ 3-4*s)) _)
lemma flat₀ {t : ℝ} (v : t ≤ 1/4) : u t = 0 := by
  rw [u,on (show 1/2 ≤ 3-4*t by linarith),off (by linarith)]
lemma flat₁ {t : ℝ} (v : 3/4 ≤ t) : u t = 2 := by
  rw [u,off (show 3-4*t ≤ 0 by linarith),sub_zero,on (by norm_num)]
lemma affine {t : ℝ} (l : 3/8 ≤ t) (h : t ≤ 5/8) : u t = 4*t-1 := by
  rw [u,on (show 1/2 ≤ 3-4*t by linarith),on (by linarith)]
  ring
lemma un (t : ℝ) : 0 ≤ u t := rn _
lemma ut (t : ℝ) : u t ≤ 2 := by
  have h := rm (show 2-ramp (3-4*t) ≤ 2 by linarith [rn (3-4*t)])
  rw [on (show (1:ℝ)/2 ≤ 2 by norm_num)] at h
  exact h
lemma mid : u (1/2) = 1 := by rw [affine (by norm_num) (by norm_num)];norm_num
lemma above {t : ℝ} (h : 1/2 < t) : 1 < u t := by
  have z := um (min_le_left t (5/8))
  rw [affine (le_min (by linarith) (by norm_num)) (min_le_right ..)] at z
  linarith [lt_min h (show (1:ℝ)/2 < 5/8 by norm_num)]
lemma below {t : ℝ} (h : t < 1/2) : u t < 1 := by
  have z := um (le_max_left t (3/8))
  rw [affine (le_max_right ..) (max_le (by linarith) (by norm_num))] at z
  linarith [max_lt h (show (3:ℝ)/8 < 1/2 by norm_num)]
lemma at_mid {t : ℝ} : u t = 1 ↔ t = 1/2 := by
  constructor
  · intro h
    rcases lt_trichotomy t (1/2) with b|b|b
    · exact False.elim ((below b).ne h)
    · exact b
    · exact False.elim ((above b).ne' h)
  rintro rfl;exact mid

structure Size where
  a : ℝ
  lo : 1/2 ≤ a
  hi : a < 1
variable (c : Size)
def lip (v : ℝ) := ramp ((v-c.a)/(1-c.a))
lemma lips : ContDiff ℝ ∞ (lip c) :=
  ramps.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma posd : 0 < 1-c.a := sub_pos.mpr c.hi
lemma lip_off {r : ℝ} (v : r ≤ c.a) : lip c r = 0 :=
  off (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) (posd c).le)
lemma lip_one : lip c 1 = 1 := by
  rw [lip,div_self (posd c).ne',on (by norm_num)]
lemma lip_mono : Monotone (lip c) := fun _ _ v =>
  rm (div_le_div_of_nonneg_right (sub_le_sub_right v _) (posd c).le)
lemma lip_strict {r s : ℝ} (h : r < s) (e : c.a < s) : lip c r < lip c s :=
  ramp_lt (div_lt_div_of_pos_right (sub_lt_sub_right h _) (posd c))
    (div_pos (sub_pos.mpr e) (posd c))
lemma lip_lt {r : ℝ} (h : r < 1) : lip c r < 1 := (lip_strict c h c.hi).trans_eq (lip_one c)
lemma lip_gt {r : ℝ} (h : 1 < r) : 1 < lip c r :=
  (lip_one c).symm.trans_lt (lip_strict c h (c.hi.trans h))
lemma lip_big {r : ℝ} (h : 3/2 ≤ r) : 2 ≤ lip c r := by
  have e : 2 ≤ (r-c.a)/(1-c.a) := (le_div_iff₀ (posd c)).mpr (by linarith [c.lo])
  rw [lip,on (by linarith)]
  exact e
lemma ln (r : ℝ) : 0 ≤ lip c r := rn _

end BK.Geo.Round
