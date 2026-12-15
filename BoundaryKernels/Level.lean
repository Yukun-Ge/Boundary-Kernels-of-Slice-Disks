import BoundaryKernels.Drift

/-! The two defining equations. The clipping is solely for the
ambient slide. The zero sets use the smooth, unclipped equations. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

def addTop (c : Size) (X Z t : ℝ) :=
  lip c X + lip c Z + (2-u t)*(1+X+Z)-1
def handle (X Z t : ℝ) := X-1+u t*ramp (1-Z)
def birthSq (c : Size) (p : P) := max (max (lip c (X p)) (lip c (Z p))-1) (1-u (T p))
def bandSq (p : P) := max (X p-1) (min (1-Z p) (2*T p-1))
def birthRd (c : Size) (p : P) := addTop c (X p) (Z p) (T p)
def bandRd (p : P) := handle (X p) (Z p) (T p)

variable {a : Orbit P}
def clip (a : Orbit P) (f : P → ℝ) (h : Continuous f)
    (m : ∀ p s, 0 < s → f p ≤ f (a.act s p))
    (z : ∀ p, f p = 0 → ∀ s, 0 < s → 0 < f (a.act s p)) : Gauge a where
  f p := min 1 (f p)
  cont := continuous_const.min h
  inc p s e := min_le_min le_rfl (m p s e)
  cross p u s e := by
    have k : f p = 0 := by
      rcases min_choice 1 (f p) with t|t <;> linarith
    exact lt_min one_pos (z p k s e)

lemma zero_min {r : ℝ} : min 1 r = 0 ↔ r = 0 := by
  constructor
  · intro t
    rcases min_choice 1 r with h|h <;> linarith
  rintro rfl;norm_num
lemma nonpos_min {r : ℝ} : min 1 r ≤ 0 ↔ r ≤ 0 := by
  rw [min_le_iff,or_iff_right (by norm_num)]
lemma nonneg_min {r : ℝ} : 0 ≤ min 1 r ↔ 0 ≤ r := by simp

variable (i : Bool) (s : ℝ) (p : P)
lemma xmore (h : 0 < s) : X p ≤ X (drift i s p) := more h _
lemma xgt (h : 0 < s) (v : 0 < X p) : X p < X (drift i s p) := gt h v
lemma zmore (h : 0 < s) : Z p ≤ Z (drift true s p) := more h _
lemma zgt (h : 0 < s) (v : 0 < Z p) : Z p < Z (drift true s p) := gt h v
lemma zless (h : 0 < s) : Z (drift false s p) ≤ Z p := less h _
lemma zlt (h : 0 < s) (v : 0 < Z p) : Z (drift false s p) < Z p := lt h v
lemma tmore (h : 0 < s) : T p ≤ T (drift false s p) := tn h _
lemma tless (h : 0 < s) : T (drift true s p) ≤ T p := tneg h _

end BK.Geo.Round
