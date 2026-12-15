import BoundaryKernels.Level

/-! A rounded birth supported in a square of side less than three.
Near the outgoing slice the slide is supported only at the corners. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable (c : Size) (w : Width)

lemma bsc : Continuous (birthSq c) :=
  ((((lips c).continuous.comp xc).max ((lips c).continuous.comp zc)).sub continuous_const).max
    (continuous_const.sub (us.continuous.comp ct))
lemma bsi (p : P) (s : ℝ) (h : 0 < s) : birthSq c p ≤ birthSq c (drift true s p) :=
  max_le_max (sub_le_sub_right (max_le_max (lip_mono c (xmore true s p h))
    (lip_mono c (zmore s p h))) _) (sub_le_sub_left (um (tless s p h)) _)
lemma bsn (p : P) (h : birthSq c p ≤ 0) : X p ≤ 1 ∧ Z p ≤ 1 ∧ 1/2 ≤ T p := by
  obtain ⟨v,g⟩ := max_le_iff.mp h
  obtain ⟨x,z⟩ := max_le_iff.mp (sub_nonpos.mp v)
  exact ⟨le_of_not_gt fun e => not_lt.mpr x (lip_gt c e),
    le_of_not_gt fun e => not_lt.mpr z (lip_gt c e),
    le_of_not_gt fun e => not_lt.mpr (sub_nonpos.mp g) (below e)⟩

lemma bsp (p : P) (h : 0 ≤ birthSq c p) : 1 ≤ X p ∨ 1 ≤ Z p ∨ T p ≤ 1/2 := by
  rcases le_max_iff.mp h with e|e
  · rcases le_max_iff.mp (sub_nonneg.mp e) with g|g
    · exact .inl (le_of_not_gt fun v => not_lt.mpr g (lip_lt c v))
    exact .inr (.inl (le_of_not_gt fun v => not_lt.mpr g (lip_lt c v)))
  exact .inr (.inr (le_of_not_gt fun v => not_lt.mpr (sub_nonneg.mp e) (above v)))

lemma bsz (p : P) (h : birthSq c p = 0) (s : ℝ) (e : 0 < s) :
    0 < birthSq c (drift true s p) := by
  rw [birthSq,lt_max_iff,sub_pos,lt_max_iff,sub_pos]
  rcases bsp c p h.ge with k|k|k
  · exact .inl (.inl (lip_gt c (k.trans_lt (xgt true s p e (by linarith)))))
  · exact .inl (.inr (lip_gt c (k.trans_lt (zgt s p e (by linarith)))))
  exact .inr (below (low e k))

def square := clip (dyn true w) (birthSq c) (bsc c) (bsi c) (bsz c)

lemma brc : Continuous (birthRd c) := by
  exact ((((lips c).continuous.comp xc).add ((lips c).continuous.comp zc)).add
    ((continuous_const.sub (us.continuous.comp ct)).mul
      ((continuous_const.add xc).add zc))).sub continuous_const

lemma bri (p : P) (s : ℝ) (h : 0 < s) : birthRd c p ≤ birthRd c (drift true s p) := by
  have x := xmore true s p h
  have z := zmore s p h
  exact sub_le_sub_right (add_le_add (add_le_add (lip_mono c x) (lip_mono c z))
    (mul_le_mul (sub_le_sub_left (um (tless s p h)) _) (add_le_add (add_le_add le_rfl x) z)
      (by linarith [xn p,zn p] : 0 ≤ 1+X p+Z p) (sub_nonneg.mpr (ut _)))) _


lemma brz (p : P) (e : birthRd c p = 0) (s : ℝ) (h : 0 < s) :
    0 < birthRd c (drift true s p) := by
  let q := drift true s p
  have x : X p ≤ X q := xmore true s p h
  have z : Z p ≤ Z q := zmore s p h
  have t : 2-u (T p) ≤ 2-u (T q) := sub_le_sub_left (um (tless s p h)) _
  have k := mul_le_mul t (show 1+X p+Z p ≤ 1+X q+Z q by linarith)
    (show 0 ≤ 1+X p+Z p by linarith [xn p,zn p]) (sub_nonneg.mpr (ut _))
  have v := lip_mono c x
  have r := lip_mono c z
  change 0 < addTop c (X q) (Z q) (T q)
  unfold birthRd addTop at e
  unfold addTop
  by_cases l : c.a < X p
  · have j := xgt true s p h (by linarith [c.lo] : 0 < X p)
    change X p < X q at j
    linarith [lip_strict c j (l.trans j)]
  by_cases f : c.a < Z p
  · have j := zgt s p h (by linarith [c.lo] : 0 < Z p)
    change Z p < Z q at j
    linarith [lip_strict c j (f.trans j)]
  rw [lip_off c (not_lt.mp l), lip_off c (not_lt.mp f)] at e
  have m : 0 < 2-u (T p) := lt_of_le_of_ne (sub_nonneg.mpr (ut _)) (by
    intro w;rw [←w] at e;norm_num at e)
  rcases (add_nonneg (xn p) (zn p)).eq_or_lt with b|b
  · have a : X p = 0 := by linarith [xn p,zn p]
    have d : Z p = 0 := by linarith [xn p,zn p]
    rw [a,d] at e
    have time0 := at_mid.mp (show u (T p) = 1 by linarith)
    have time1 : u (T q) < 1 := below (low h time0.le)
    linarith [ln c (X q),ln c (Z q),
      mul_nonneg (sub_nonneg.mpr (ut (T q))) (add_nonneg (xn q) (zn q))]
  have D : 1+X p+Z p < 1+X q+Z q := by
    rcases lt_or_ge 0 (X p) with j|j
    · have y : X p < X q := xgt true s p h j
      linarith
    have y : Z p < Z q := zgt s p h (by linarith)
    linarith
  linarith [lt_of_lt_of_le (mul_lt_mul_of_pos_left D m)
    (mul_le_mul_of_nonneg_right t (show 0 ≤ 1+X q+Z q by linarith [xn q,zn q])),
    ln c (X q),ln c (Z q)]

def bowl := clip (dyn true w) (birthRd c) (brc c) (bri c) (brz c)

lemma birth_between : Straddles (square c w) (bowl c w) := by
  constructor
  · intro p h
    obtain ⟨x,z,t⟩ := bsn c p (nonpos_min.mp h)
    apply lt_of_le_of_lt (min_le_right _ _)
    let q := drift true (-1) p
    have e : u (T q) = 2 := by
      change u (time (- -1) p.2) = 2
      rw [neg_neg]; exact flat₁ (later t)
    have l : X q < 1/2 := small x
    have k : Z q < 1/2 := small z
    change addTop c (X q) (Z q) (T q) < 0
    rw [addTop,e,lip_off c (l.le.trans c.lo),lip_off c (k.le.trans c.lo)]
    norm_num
  · intro p h
    let q := drift true 1 p
    apply lt_min one_pos
    change 0 < addTop c (X q) (Z q) (T q)
    unfold addTop
    have k := mul_nonneg (sub_nonneg.mpr (ut (T q)))
      (show 0 ≤ 1+X q+Z q by linarith [xn q,zn q])
    rcases bsp c p (nonneg_min.mp h) with b|b|b
    · have j : X p < X q := xgt true 1 p one_pos (by linarith)
      linarith [lip_gt c (b.trans_lt j),ln c (Z q)]
    · have j : Z p < Z q := zgt 1 p one_pos (by linarith)
      linarith [lip_gt c (b.trans_lt j),ln c (X q)]
    have j : u (T q) = 0 := flat₀ (earlier b)
    rw [j]
    linarith [ln c (X q),ln c (Z q),xn q,zn q]

end BK.Geo.Round
