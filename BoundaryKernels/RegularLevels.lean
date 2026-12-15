import BoundaryKernels.FlatBirth
import BoundaryKernels.FlatSaddle

/-! Regular values in the event chart. Gradients here are computed
from the actual smooth defining equation, including the old edges. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable (c : Size)
def eqn (i : Bool) (x z t : ℝ) := if i then addTop c (x^2) (z^2) t else handle (x^2) (z^2) t
def fx (i : Bool) (x z t : ℝ) := deriv (fun r => eqn c i r z t) x
def fz (i : Bool) (x z t : ℝ) := deriv (fun r => eqn c i x r t) z
def ft (i : Bool) (x z t : ℝ) := deriv (fun r => eqn c i x z r) t

lemma smooth (i : Bool) : ContDiff ℝ ∞ (fun p : D × ℝ => eqn c i p.1.1 p.1.2 p.2) := by
  have x : ContDiff ℝ ∞ (fun p : D × ℝ => p.1.1 ^ 2) := contDiff_fst.fst.pow 2
  have z : ContDiff ℝ ∞ (fun p : D × ℝ => p.1.2 ^ 2) := contDiff_fst.snd.pow 2
  have t : ContDiff ℝ ∞ (fun p : D × ℝ => u p.2) := us.comp contDiff_snd
  cases i
  · exact (x.sub contDiff_const).add (t.mul (ramps.comp (contDiff_const.sub z)))
  exact ((((lips c).comp x).add ((lips c).comp z)).add
    ((contDiff_const.sub t).mul ((contDiff_const.add x).add z))).sub contDiff_const

lemma dlip {r : ℝ} (h : c.a < r) : 0 < deriv (lip c) r := by
  have j := ((hasDerivAt_id' r).sub_const c.a).div_const (1-c.a)
  have e := ramps.differentiable (by simp) ((r-c.a)/(1-c.a))
  have b : HasDerivAt (lip c) _ r := e.hasDerivAt.comp r j
  rw [b.deriv]
  exact mul_pos (dr (div_pos (sub_pos.mpr h) (posd c))) (one_div_pos.mpr (posd c))

lemma diff2 (r : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
  simpa using (hasDerivAt_id' r).pow 2
lemma lip2 (r : ℝ) :
    HasDerivAt (fun x : ℝ => lip c (x^2)) (deriv (lip c) (r^2)*(2*r)) r :=
  ((lips c).differentiable (by simp) _).hasDerivAt.comp r (diff2 r)
lemma birth_x (x z t : ℝ) :
    fx c true x z t = (deriv (lip c) (x^2)+(2-u t))*(2*x) := by
  have d := (((lip2 c x).add_const (lip c (z^2))).add
    ((((diff2 x).const_add 1).add_const (z^2)).const_mul (2-u t))).sub_const 1
  rw [fx,add_mul]
  exact d.deriv
lemma birth_z (x z t : ℝ) :
    fz c true x z t = (deriv (lip c) (z^2)+(2-u t))*(2*z) := by
  have d := (((lip2 c z).const_add (lip c (x^2))).add
    (((diff2 z).const_add (1+x^2)).const_mul (2-u t))).sub_const 1
  rw [fz,add_mul]
  exact d.deriv
lemma saddle_x (x z t : ℝ) : fx c false x z t = 2*x :=
  (((diff2 x).sub_const 1).add_const (u t * ramp (1-z^2))).deriv
lemma saddle_z (x z t : ℝ) :
    fz c false x z t = u t * (deriv ramp (1-z^2)* -(2*z)) := by
  have d := (ramps.differentiable (by simp) (1-z^2)).hasDerivAt.comp z ((diff2 z).const_sub 1)
  exact ((d.const_mul (u t)).const_add (x^2-1)).deriv

lemma vanish {x t : ℝ} (h : (deriv (lip c) (x^2)+(2-u t))*(2*x) = 0) :
    x = 0 ∨ (u t = 2 ∧ lip c (x^2) = 0) := by
  rcases mul_eq_zero.mp h with b|b
  · have n := increasing_slope (lip_mono c) ((lips c).differentiable (by simp) (x^2))
    refine .inr ⟨by linarith [ut t],lip_off c ?_⟩
    exact le_of_not_gt fun e => by linarith [dlip c e,ut t]
  exact .inl (by linarith)

lemma l0 : lip c (0^2) = 0 := lip_off c (by linarith [c.lo])
lemma at_origin (i : Bool) (t : ℝ) :
    eqn c i 0 0 t = (if i then 1-u t else u t-1) := by
  cases i <;> simp only [eqn,addTop,handle,l0,Bool.false_eq_true,if_false,if_true]
  · rw [on (by norm_num)];ring
  ring
lemma level_critical (i : Bool) (x z t : ℝ) :
    eqn c i x z t = 0 ∧ fx c i x z t = 0 ∧ fz c i x z t = 0 ↔
      x = 0 ∧ z = 0 ∧ t = 1/2 := by
  have centre {j : Bool} {r : ℝ} (e : eqn c j 0 0 r = 0) : r = 1/2 := by
    rw [at_origin] at e
    apply at_mid.mp
    split at e <;> linarith
  constructor
  · rintro ⟨e,h,k⟩
    cases i
    · rw [saddle_x] at h
      have l : x = 0 := by linarith
      subst x
      rw [saddle_z] at k
      have j : 0^2-1+u t*ramp (1-z^2) = 0 := e
      have a : u t ≠ 0 := by intro b;rw [b] at j;norm_num at j
      have b : 0 < 1-z^2 := by
        apply lt_of_not_ge;intro f;rw [off f] at j;norm_num at j
      have d := (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left a)).resolve_left (dr b).ne'
      have m : z = 0 := by linarith
      subst z
      exact ⟨rfl,rfl,centre e⟩
    rw [birth_x] at h
    rw [birth_z] at k
    have v : u t ≠ 2 := by
      intro a
      have x0 := (vanish c h).elim (fun f => f.symm ▸ l0 c) And.right
      have z0 := (vanish c k).elim (fun f => f.symm ▸ l0 c) And.right
      change addTop c (x^2) (z^2) t = 0 at e
      rw [addTop,x0,z0,a] at e
      norm_num at e
    have a := (vanish c h).resolve_right (fun b => v b.1)
    have b := (vanish c k).resolve_right (fun b => v b.1)
    subst x z
    exact ⟨rfl,rfl,centre e⟩
  rintro ⟨rfl,rfl,rfl⟩
  cases i <;> simp only [at_origin,mid,saddle_x,saddle_z,birth_x,birth_z] <;> simp

lemma centre_time (i : Bool) : ft c i 0 0 (1/2) = if i then -4 else 4 := by
  have k : HasDerivAt u 4 (1/2) := by
    have h := (((hasDerivAt_id' ((1:ℝ)/2)).const_mul 4).sub_const 1)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show (3:ℝ)/8 < 1/2 by norm_num)
      (show (1:ℝ)/2 < 5/8 by norm_num)] with t ht
    exact affine ht.1.le ht.2.le
  cases i
  · simpa only [ft, at_origin,Bool.false_eq_true,if_false] using (k.sub_const 1).deriv
  simpa only [ft, at_origin,if_true] using (k.const_sub 1).deriv

end BK.Geo.Round
