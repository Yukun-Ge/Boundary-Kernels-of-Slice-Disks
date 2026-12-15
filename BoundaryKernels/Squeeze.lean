import BoundaryKernels.Neighbour
import BoundaryKernels.Surgery

/-! Compress all three axes into an open tube without bending the
central square. A transparent affine collar extends strictly past the closed cube. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Topology unitInterval
namespace BK.Geo.Tubular
open Arc

def frac (x : ℝ) := x/(1+|x|)
def pin (x : ℝ) := min 1 (max (-1) x)
def edge (r : ℝ) := 1+|r|/4
def pad (r x : ℝ) := min (edge r) (max (-edge r) x)
def trim (r x : ℝ) := pad r x + r/2 * frac (x-pad r x)

lemma narrow (x : ℝ) : |frac x| < 1 := by
  rw [frac,abs_div,abs_of_pos (by positivity : 0 < 1 + |x|),div_lt_iff₀ (by positivity)]
  linarith
lemma ordered : StrictMono frac := by
  intro x y xy
  rw [frac,frac,div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 x with a|a
  · rw [abs_of_nonneg a,abs_of_pos (a.trans_lt xy)]
    nlinarith
  rcases le_total y 0 with b|b
  · rw [abs_of_nonpos b,abs_of_neg (xy.trans_le b)]
    nlinarith
  rw [abs_of_nonpos a,abs_of_nonneg b]
  nlinarith

theorem line_open {f : ℝ → ℝ} (h : Continuous f) (m : StrictMono f) : IsOpenEmbedding f := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap h m.injective
  intro S hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,u,⟨a,b⟩,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
  obtain ⟨s,ls,sx⟩ := exists_between a
  obtain ⟨t,xt,tu⟩ := exists_between b
  have sub : Icc s t ⊆ S := fun _ he => v ⟨ls.trans_le he.1,he.2.trans_lt tu⟩
  exact mem_of_superset (Icc_mem_nhds (m sx) (m xt))
    ((intermediate_value_Icc (sx.trans xt).le h.continuousOn).trans (image_mono sub))

lemma pinBound (x : ℝ) : pin x ∈ Icc (-1) 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
lemma moving (r : ℝ) {x y : ℝ} (e : x ≤ y) : x-pad r x ≤ y-pad r y := by
  unfold pad
  simp only [min_def,max_def]
  split_ifs <;> linarith

variable {r : ℝ} (hr : 0 < r)
include hr in
lemma increasing : StrictMono (trim r) := by
  intro x y h
  have u : pad r x ≤ pad r y := min_le_min le_rfl (max_le_max le_rfl h.le)
  rcases u.eq_or_lt with e|e
  · unfold trim
    rw [e]
    have k := mul_lt_mul_of_pos_left (ordered (show x - pad r y < y - pad r y by linarith)) (half_pos hr)
    linarith
  exact add_lt_add_of_lt_of_le e
    (mul_le_mul_of_nonneg_left (ordered.monotone (moving r h.le)) (half_pos hr).le)

lemma broad {x : ℝ} (hx : x ∈ Icc (-edge r) (edge r)) : trim r x = x := by
  simp [trim,pad,max_eq_right hx.1,min_eq_right hx.2,frac]
lemma fixed {x : ℝ} (hx : x ∈ Icc (-1) 1) : trim r x = x := by
  apply broad
  unfold edge
  exact ⟨by linarith [hx.1,abs_nonneg r],by linarith [hx.2,abs_nonneg r]⟩

include hr in
lemma near_pin (x : ℝ) : |trim r x - pin x| < r := by
  have e : |pad r x - pin x| ≤ r/4 := by
    rw [abs_le]
    unfold pad pin edge
    rw [abs_of_pos hr]
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  have i := abs_add_le (pad r x - pin x) (r/2 * frac (x-pad r x))
  rw [abs_mul,abs_of_pos (half_pos hr)] at i
  rw [trim,add_sub_right_comm]
  linarith [mul_lt_mul_of_pos_left (narrow (x-pad r x)) (half_pos hr)]
lemma tn : trim r (-1) = -1 := fixed (by norm_num)
lemma tz : trim r 0 = 0 := fixed (by norm_num)
lemma tp : trim r 1 = 1 := fixed (by norm_num)

def stretch (r x : ℝ) := (trim r x + 1)/2
def reduce (r x : ℝ) := r/3 * trim r x
def fit (r : ℝ) : E → E := Prod.map (Prod.map (stretch r) (reduce r)) (reduce r)

lemma ct (r : ℝ) : Continuous (trim r) := by
  unfold trim frac pad edge
  fun_prop (disch := intros;positivity)
include hr in
theorem embed : IsOpenEmbedding (fit r) := by
  have a : IsOpenEmbedding (stretch r) :=
    line_open (((ct r).add continuous_const).div_const _) (fun x y h => by
      unfold stretch;linarith [increasing hr h])
  have b : IsOpenEmbedding (reduce r) :=
    line_open (continuous_const.mul (ct r)) (fun _ _ h => mul_lt_mul_of_pos_left
      (increasing hr h) (by positivity))
  exact (a.prodMap b).prodMap b

include hr in
theorem correct (p : E) : legal (fit r p) ↔ Cuff.miss p ∨ Cuff.Thin p.1.1 := by
  have h := (increasing hr).injective
  have e : reduce r p.1.2 ≠ 0 ↔ p.1.2 ≠ 0 := by
    unfold reduce
    rw [mul_ne_zero_iff]
    simpa only [tz, and_iff_right (by positivity : r/3 ≠ 0)] using
      (and_iff_right (by positivity : r/3 ≠ 0)).trans (not_congr
        (show trim r p.1.2 = 0 ↔ p.1.2 = 0 by rw [←tz (r:=r),h.eq_iff,tz]))
  have a : stretch r p.1.1 ≠ 0 ↔ p.1.1 ≠ -1 := by
    apply not_congr
    have t : trim r p.1.1 = trim r (-1) ↔ p.1.1 = -1 := h.eq_iff
    rw [tn] at t
    unfold stretch
    rw [←t]; constructor <;> intro he <;> linarith
  have b : stretch r p.1.1 ≠ 1 ↔ p.1.1 ≠ 1 := by
    apply not_congr
    have t : trim r p.1.1 = trim r 1 ↔ p.1.1 = 1 := h.eq_iff
    rw [tp] at t
    unfold stretch
    rw [←t]; constructor <;> intro he <;> linarith
  change reduce r p.1.2 ≠ 0 ∨ (stretch r p.1.1 ≠ 0 ∧ stretch r p.1.1 ≠ 1) ↔ _
  rw [e,a,b,Cuff.miss,Cuff.Wide,Cuff.Thin]
  rw [or_assoc]
  apply or_congr_right
  constructor
  · rintro ⟨u,v⟩
    rcases lt_or_gt_of_ne u with l|l
    · exact Or.inl (Or.inl l)
    rcases lt_or_gt_of_ne v with k|k
    · exact Or.inr ⟨l,k⟩
    exact Or.inl (Or.inr k)
  · rintro ((l|l)|⟨l,k⟩) <;> constructor <;> linarith
end BK.Geo.Tubular
