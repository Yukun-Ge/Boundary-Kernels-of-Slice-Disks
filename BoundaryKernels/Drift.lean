import BoundaryKernels.Slide
import BoundaryKernels.Ramp

/-! Orbits expanding the first coordinate. At birth time decreases
and both spatial coordinates expand. At fusion the second contracts. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 150000

open Real
abbrev P := E × I
def den (s : ℝ) (t : I) := exp (3*s) * t + (1-(t:ℝ))
lemma dp (s : ℝ) (t : I) : 0 < den s t := by
  rcases t.2.1.eq_or_lt with h|h
  · simp [den,←h]
  exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) h) (sub_nonneg.mpr t.2.2)
def time (s : ℝ) (t : I) : I :=
  ⟨exp (3*s)*t/den s t,div_nonneg (mul_nonneg (exp_pos _).le t.2.1) (dp _ _).le,
    (div_le_one (dp s t)).mpr (le_add_of_nonneg_right (sub_nonneg.mpr t.2.2))⟩
lemma tc : Continuous (fun q : ℝ × I => time q.1 q.2) := by
  apply Continuous.subtype_mk
  apply Continuous.div
  · fun_prop
  · unfold den;fun_prop
  exact fun _ => (dp _ _).ne'
@[simp] lemma t0 (s : ℝ) : time s 0 = 0 := by apply Subtype.ext;simp [time]
@[simp] lemma t1 (s : ℝ) : time s 1 = 1 := by apply Subtype.ext;simp [time,den]
@[simp] lemma zero_time (t : I) : time 0 t = t := by apply Subtype.ext;simp [time,den]
lemma tadd (r s : ℝ) (t : I) : time r (time s t) = time (r+s) t := by
  apply Subtype.ext
  change exp (3*r)*(time s t:ℝ)/den r (time s t) = exp (3*(r+s))*t/den (r+s) t
  rw [div_eq_div_iff (dp _ _).ne' (dp _ _).ne']
  change exp (3*r)*(exp (3*s)*t/den s t)*den (r+s) t =
    exp (3*(r+s))*t*(exp (3*r)*(exp (3*s)*t/den s t)+(1-exp (3*s)*t/den s t))
  field_simp [(dp s t).ne']
  unfold den
  rw [mul_add (3:ℝ) r s,exp_add]
  ring

lemma tn {s : ℝ} (h : 0 < s) (t : I) : (t:ℝ) ≤ time s t := by
  change (t:ℝ) ≤ exp (3*s)*t/den s t
  rw [le_div_iff₀ (dp _ _),den]
  have l := Real.one_le_exp (show 0 ≤ 3*s by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr l) (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))]
lemma tneg {s : ℝ} (h : 0 < s) (t : I) : (time (-s) t:ℝ) ≤ t := by
  simpa [tadd] using tn h (time (-s) t)
lemma high {s : ℝ} (h : 0 < s) {t : I} (e : 1/2 ≤ (t:ℝ)) : 1/2 < (time s t:ℝ) := by
  change 1/2 < exp (3*s)*t/den s t
  rw [lt_div_iff₀ (dp _ _),den]
  linarith [mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr (show (0:ℝ) < 3*s by linarith))
    (show 0 < (t:ℝ) by linarith)]
lemma low {s : ℝ} (h : 0 < s) {t : I} (e : (t:ℝ) ≤ 1/2) : (time (-s) t:ℝ) < 1/2 := by
  apply lt_of_not_ge
  intro v
  have k := high h v
  rw [tadd,add_neg_cancel,zero_time] at k
  exact not_lt.mpr e k
lemma later {t : I} (e : 1/2 ≤ (t:ℝ)) : 3/4 ≤ (time 1 t:ℝ) := by
  change 3/4 ≤ exp (3*1)*t/den 1 t
  rw [le_div_iff₀ (dp _ _),den,mul_one]
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 3) t.2.1]
lemma earlier {t : I} (e : (t:ℝ) ≤ 1/2) : (time (-1) t:ℝ) ≤ 1/4 := by
  change exp (3*(-1))*t/den (-1) t ≤ 1/4
  rw [div_le_iff₀ (dp _ _),den,mul_neg_one,exp_neg]
  have b : (exp 3)⁻¹ ≤ 1/4 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.add_one_le_exp 3]
  linarith [mul_le_mul_of_nonneg_right b t.2.1]

def grow (s r : ℝ) := exp s * r
lemma grow_eq (r : ℝ) : grow 0 r = r := by simp [grow]
lemma grow_add (s t r : ℝ) : grow s (grow t r) = grow (s+t) r := by
  rw [grow,grow,grow,exp_add,mul_assoc]
lemma more {s : ℝ} (h : 0 < s) (r : ℝ) : r^2 ≤ (grow s r)^2 := by
  rw [grow,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (Real.one_le_exp h.le))
lemma gt {s r : ℝ} (h : 0 < s) (e : 0 < r^2) : r^2 < (grow s r)^2 := by
  rw [grow,mul_pow]
  exact lt_mul_of_one_lt_left e (one_lt_pow₀ (Real.one_lt_exp_iff.mpr h) (by decide))
lemma less {s : ℝ} (h : 0 < s) (r : ℝ) : (grow (-s) r)^2 ≤ r^2 := by
  simpa [grow_add,grow_eq] using more h (grow (-s) r)
lemma lt {s r : ℝ} (h : 0 < s) (e : 0 < r^2) : (grow (-s) r)^2 < r^2 := by
  have p : 0 < grow (-s) r ^ 2 := by rw [grow,mul_pow]; exact mul_pos (by positivity) e
  simpa [grow_add,grow_eq] using gt h p
lemma small {r : ℝ} (h : r^2 ≤ 1) : (grow (-1) r)^2 < 1/2 := by
  rw [grow,mul_pow,exp_neg,inv_pow,inv_mul_lt_iff₀ (by positivity)]
  nlinarith [Real.add_one_le_exp 1]
lemma tiny {s r : ℝ} (h : 0 < s) (e : r^2 ≤ 1) : (grow (-s) r)^2 < 1 := by
  rcases e.eq_or_lt with g|g
  · exact (lt h (by linarith : 0 < r^2)).trans_eq g
  exact (less h _).trans_lt g

structure Width where
  val : ℝ
  pos : 0 < val
def weight (w : Width) (y : ℝ) := max 0 (1-|y|/w.val)
lemma weight₀ (w : Width) : weight w 0 = 1 := by simp [weight]
lemma weight_out (w : Width) {y : ℝ} (v : w.val ≤ |y|) : weight w y = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div w.pos).mpr v))

def drift (i : Bool) (s : ℝ) (p : P) : P :=
  (((grow s p.1.1.1,p.1.1.2),grow (if i then s else -s) p.1.2),
    time (if i then -s else s) p.2)
def dyn (i : Bool) (w : Width) : Orbit P where
  act := drift i
  cont := by
    have h : Continuous (fun q : P × ℝ => if i then q.2 else -q.2) := by
      cases i
      · exact continuous_snd.neg
      · exact continuous_snd
    have k : Continuous (fun q : P × ℝ => if i then -q.2 else q.2) := by
      cases i
      · exact continuous_snd
      · exact continuous_snd.neg
    have cp : Continuous (fun q : P × ℝ => q.1) := continuous_fst
    have cr : Continuous (fun q : P × ℝ => q.2) := continuous_snd
    have tc' := tc.comp (k.prodMk cp.snd)
    have tf := ((cr.rexp.mul cp.fst.fst.fst).prodMk cp.fst.fst.snd).prodMk
      (h.rexp.mul cp.fst.snd)
    exact tf.prodMk tc'
  zero p := by simp [drift,grow_eq]
  add r s p := by cases i <;> simp [drift,grow_add,tadd,neg_add,add_comm]
  weight p := weight w p.1.1.2
  cw := by unfold weight;fun_prop
  wn _ := le_max_left ..
  wo _ := max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) w.pos.le))
  inv _ _ := rfl
def X (p : P) := p.1.1.1 ^ 2
def Y (p : P) := p.1.1.2
def Z (p : P) := p.1.2 ^ 2
def T (p : P) := (p.2:ℝ)
lemma xn (p : P) : 0 ≤ X p := sq_nonneg _
lemma zn (p : P) : 0 ≤ Z p := sq_nonneg _
lemma xc : Continuous X := by unfold X;fun_prop
lemma zc : Continuous Z := by unfold Z;fun_prop
lemma ct : Continuous T := by unfold T;fun_prop
end BK.Geo.Round
