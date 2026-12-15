import BoundaryKernels.Spatial

/-! Normalized local coordinates at two straight pieces of a link. Only the
pieces at the ends need be vertical. There are no restrictions on the
link in the complement of the two endpoint neighborhoods. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Fusion
open Arc

def line (t : ℝ) : E := ((t,0),0)

structure Straight (Ω : Set E) : Prop where
  interior : IsOpen Ω
  left : ∀ᶠ x in 𝓝 (line 0), x ∈ Ω ↔ x.1 ≠ (line 0).1
  right : ∀ᶠ x in 𝓝 (line 1), x ∈ Ω ↔ x.1 ≠ (line 1).1

structure Gap (Ω : Set E) (d : ℝ) : Prop where
  pos : 0 < d
  small : d < 1/4
  L : ∀ t : ℝ, 0 < t → t ≤ d → line t ∈ Ω
  R : ∀ t : ℝ, 1-d ≤ t → t < 1 → line t ∈ Ω

lemma sl : ContDiff ℝ ∞ line :=
  (contDiff_id.prodMk contDiff_const).prodMk contDiff_const

variable {Ω : Set E} {d : ℝ}

theorem gap (h : Straight Ω) : ∃ d, Gap Ω d := by
  obtain ⟨l,hl,ul⟩ := Metric.mem_nhds_iff.mp
    (sl.continuous.continuousAt (x:=0) h.left)
  obtain ⟨r,hr,ur⟩ := Metric.mem_nhds_iff.mp
    (sl.continuous.continuousAt (x:=1) h.right)
  let s := min (min l r) (1/4)
  have hs : 0 < s := by unfold s; positivity
  have a : s ≤ l := le_trans (min_le_left ..) (min_le_left ..)
  have b : s ≤ r := le_trans (min_le_left ..) (min_le_right ..)
  refine ⟨s/2, half_pos hs,(half_lt_self hs).trans_le (min_le_right _ _),?_,?_⟩
  · intro t u v
    have ht : t ∈ Metric.ball 0 l := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos u]
      linarith
    exact (ul ht).mpr (fun e => u.ne' (congrArg Prod.fst e))
  · intro t u v
    have ht : t ∈ Metric.ball 1 r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr v)]
      linarith
    exact (ur ht).mpr (fun e => v.ne (congrArg Prod.fst e))

variable (j : Gap Ω d)

def start (j : Gap Ω d) : Ω := ⟨line d,j.L _ j.pos le_rfl⟩
def stop (j : Gap Ω d) : Ω := ⟨line (1-d),j.R _ le_rfl (sub_lt_self _ j.pos)⟩
def ramp (d t : ℝ) := (t-d)/(1-2*d)
def mid (d t : ℝ) := d+(1-2*d)*t
def cut (d : ℝ) (t : I) : I := projIcc 0 1 zero_le_one (ramp d t)

include j in
lemma dpos : 0 < 1-2*d := by linarith [j.small]
include j in
lemma mid_mem (s : I) : d ≤ mid d s ∧ mid d s ≤ 1-d := by
  have hd := dpos j
  unfold mid
  constructor <;> nlinarith [s.2.1,s.2.2]
include j in
lemma cut_mid (s : I) : ∀ z : I, (z : ℝ) = mid d s → cut d z = s := by
  intro z hz
  have h : ramp d z = s := by
    rw [ramp,hz,mid,add_sub_cancel_left,mul_div_cancel_left₀ _ (dpos j).ne']
  rw [cut,h,projIcc_val]
include j in
lemma cutL {t : I} (ht : (t:ℝ) ≤ d) : cut d t = 0 := by
  exact projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (dpos j).le)
include j in
lemma cutR {t : I} (ht : 1-d ≤ (t:ℝ)) : cut d t = 1 := by
  exact projIcc_of_right_le zero_le_one ((le_div_iff₀ (dpos j)).mpr (by linarith))

def atMid (j : Gap Ω d) (s : I) : I :=
  ⟨mid d s,(j.pos.le.trans (mid_mem j s).1),
    (mid_mem j s).2.trans (sub_le_self _ j.pos.le)⟩

lemma mid0 : atMid j 0 = (⟨d,j.pos.le,by linarith [j.small]⟩ : I) :=
  Subtype.ext (by simp [atMid,mid])
lemma mid1 : atMid j 1 = (⟨1-d,by linarith [j.small],by linarith [j.pos]⟩ : I) :=
  Subtype.ext (by simp [atMid,mid];ring)
lemma midc : Continuous (atMid j) := by
  unfold atMid mid
  fun_prop
include j in
lemma ac (s : I) : 0 < a (mid d s) := by
  have h := mid_mem j s
  exact mul_pos (j.pos.trans_le h.1) (by linarith [h.2,j.pos])

def level (t : ℝ) (z : E) : E := line t + a t • z

def lift (p : Path (start j) (stop j)) (t : I) :=
  let s := cut d t
  (a (mid d s))⁻¹ • ((p s).val - line (mid d s))

variable (p : Path (start j) (stop j))

lemma liftL {t : I} (ht : (t:ℝ) ≤ d) : lift j p t = 0 := by
  simp [lift,cutL j ht,p.source,start,mid]
lemma liftR {t : I} (ht : 1-d ≤ (t:ℝ)) : lift j p t = 0 := by
  have e : mid d (1:I) = 1-d := by simp [mid]; ring
  simp only [lift,cutR j ht,p.target,stop,e,sub_self,smul_zero]

lemma cutc : Continuous (cut d) := by
  unfold cut ramp projIcc
  exact Continuous.subtype_mk (by fun_prop) _

lemma liftc : Continuous (lift j p) := by
  have h : Continuous fun t : I => mid d (cut d t) :=
    (midc j |>.subtype_val).comp cutc
  exact ((ha.continuous.comp h).inv₀ (fun t => (ac j (cut d t)).ne')).smul
    (((continuous_subtype_val.comp p.continuous).comp cutc).sub (sl.continuous.comp h))

lemma middle (s : I) : level (atMid j s) (lift j p (atMid j s)) = (p s).val := by
  simp only [lift,cut_mid j s (atMid j s) rfl]
  simp only [atMid,level,
    smul_inv_smul₀ (ac j s).ne',add_sub_cancel]

lemma avoids (t : I) (ht : 0 < (t:ℝ)) (ht' : (t:ℝ) < 1) : level t (lift j p t) ∈ Ω := by
  by_cases l : (t:ℝ) ≤ d
  · simpa only [level,liftL j p l,smul_zero,add_zero] using j.L _ ht l
  by_cases r : 1-d ≤ (t:ℝ)
  · simpa only [level,liftR j p r,smul_zero,add_zero] using j.R _ r ht'
  have a : ramp d t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) (dpos j).le,(div_le_iff₀ (dpos j)).mpr (by linarith)⟩
  have e : atMid j (cut d t) = t := by
    apply Subtype.ext
    change mid d (cut d t) = t
    rw [cut,projIcc_of_mem zero_le_one a]
    change mid d (ramp d t) = t
    rw [mid,ramp,mul_div_cancel₀ _ (dpos j).ne',add_sub_cancel]
  have z := middle j p (cut d t)
  rw [e] at z
  rw [z]
  exact (p _).property
end BK.Geo.Fusion
