import BoundaryKernels.Level

/-! Fusion. The max-min equation includes the four vertical rays beyond
the corners, with equality throughout at the prescribed critical time. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable (w : Width)
lemma ssc : Continuous bandSq := (xc.sub continuous_const).max
  ((continuous_const.sub zc).min ((continuous_const.mul ct).sub continuous_const))
lemma ssi (p : P) (s : ℝ) (h : 0 < s) : bandSq p ≤ bandSq (drift false s p) :=
  max_le_max (sub_le_sub_right (xmore false s p h) _)
    (min_le_min (sub_le_sub_left (zless s p h) _) (sub_le_sub_right (mul_le_mul_of_nonneg_left (tmore s p h) (by norm_num : (0:ℝ) ≤ 2)) _))

lemma ssn (p : P) : bandSq p ≤ 0 ↔ X p ≤ 1 ∧ (1 ≤ Z p ∨ T p ≤ 1/2) := by
  simp only [bandSq,max_le_iff,sub_nonpos,min_le_iff,show 2*T p ≤ 1 ↔ T p ≤ 1/2 by constructor <;> intro e <;> linarith]
lemma ssp (p : P) : 0 ≤ bandSq p ↔ 1 ≤ X p ∨ Z p ≤ 1 ∧ 1/2 ≤ T p := by
  simp only [bandSq,le_max_iff,sub_nonneg,le_min_iff,show 1 ≤ 2*T p ↔ 1/2 ≤ T p by constructor <;> intro e <;> linarith]
lemma ssz (p : P) (e : bandSq p = 0) (s : ℝ) (h : 0 < s) :
    0 < bandSq (drift false s p) := by
  rw [bandSq,lt_max_iff,sub_pos,lt_min_iff,sub_pos,sub_pos]
  rcases (ssp p).mp e.ge with v|⟨z,t⟩
  · exact .inl (v.trans_lt (xgt false s p h (by linarith)))
  exact .inr ⟨tiny h z,by have l : 1/2 < T (drift false s p) := high h t;linarith⟩
def crease := clip (dyn false w) bandSq ssc ssi ssz

lemma src : Continuous bandRd := (xc.sub continuous_const).add
  ((us.continuous.comp ct).mul (ramps.continuous.comp (continuous_const.sub zc)))
lemma mult (p : P) (s : ℝ) (h : 0 < s) :
    u (T p)*ramp (1-Z p) ≤ u (T (drift false s p))*ramp (1-Z (drift false s p)) :=
  mul_le_mul (um (tmore s p h)) (rm (sub_le_sub_left (zless s p h) _)) (rn _) (un _)
lemma sri (p : P) (s : ℝ) (h : 0 < s) : bandRd p ≤ bandRd (drift false s p) :=
  add_le_add (sub_le_sub_right (xmore false s p h) _) (mult p s h)

lemma srz (p : P) (e : bandRd p = 0) (s : ℝ) (h : 0 < s) :
    0 < bandRd (drift false s p) := by
  let q := drift false s p
  change X p-1+u (T p)*ramp (1-Z p) = 0 at e
  change 0 < X q-1+u (T q)*ramp (1-Z q)
  rcases (xn p).eq_or_lt with k|k
  · rw [←k] at e
    have t : 0 < u (T p) := lt_of_le_of_ne (un _) (by intro j;rw [←j] at e;norm_num at e)
    have z : Z p < 1 := by
      apply lt_of_not_ge
      intro j
      rw [off (sub_nonpos.mpr j)] at e
      norm_num at e
    rcases (zn p).eq_or_lt with b|b
    · rw [←b,sub_zero,on (by norm_num)] at e
      have te := at_mid.mp (show u (T p) = 1 by linarith)
      have a : 1 < u (T q) := above (high h te.ge)
      have j : Z q ≤ Z p := zless s p h
      have f : Z q = 0 := by linarith [zn q]
      rw [f,sub_zero,on (by norm_num)]
      linarith [xn q]
    have d : Z q < Z p := zlt s p h b
    have l := ramp_lt (sub_lt_sub_left d 1) (sub_pos.mpr (d.trans z))
    have u1 : u (T p) ≤ u (T q) := um (tmore s p h)
    linarith [xn q,mul_lt_mul_of_pos_left l t,mul_le_mul_of_nonneg_right u1 (rn (1-Z q))]
  exact e.symm.trans_lt (add_lt_add_of_lt_of_le
    (sub_lt_sub_right (xgt false s p h k) _) (mult p s h))

def neck := clip (dyn false w) bandRd src sri srz

lemma fusion_between : Straddles (crease w) (neck w) := by
  constructor
  · intro p e
    obtain ⟨x,h⟩ := (ssn p).mp (nonpos_min.mp e)
    apply lt_of_le_of_lt (min_le_right _ _)
    let q := drift false (-1) p
    have j : X q < 1 := tiny one_pos x
    change X q - 1 + u (T q) * ramp (1-Z q) < 0
    rcases h with z|t
    · have k : 1 ≤ Z q := by
        change 1 ≤ (grow (- -1) p.1.2)^2
        rw [neg_neg]
        exact z.trans (more one_pos _)
      rw [off (sub_nonpos.mpr k),mul_zero,add_zero]
      exact sub_neg.mpr j
    have f : u (T q) = 0 := flat₀ (earlier t)
    rw [f,zero_mul,add_zero]
    exact sub_neg.mpr j
  · intro p e
    apply lt_min one_pos
    let q := drift false 1 p
    change 0 < X q - 1 + u (T q) * ramp (1-Z q)
    rcases (ssp p).mp (nonneg_min.mp e) with x|⟨z,t⟩
    · have l : X p < X q := xgt false 1 p one_pos (by linarith)
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr (x.trans_lt l)) (mul_nonneg (un _) (rn _))
    have k : Z q < 1/2 := small z
    have f : u (T q) = 2 := flat₁ (later t)
    rw [f,on (by linarith)]
    linarith [xn q]

end BK.Geo.Round
