import BoundaryKernels.SkinExample

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Example
open Round
def height (p : D) (s : ℝ) := (s*p.1)^2 + rise (s*p.2) + rise (s*(1-‖p‖))
lemma height_cont : Continuous (fun a : D × ℝ => height a.1 a.2) := by
  have h := smooth_rise.continuous
  unfold height;fun_prop

lemma rad_zero (p : D) : height p 0 = 0 := by simp [height]
lemma rad_max (p : D) : 1 < height p 4 := by
  have a := rises (4*p.2)
  have b := rises (4*(1-‖p‖))
  unfold height
  rcases le_total ‖p‖ (1/2) with l|l
  · have j := big (show 4 ≤ (4*(1-‖p‖))^2 by nlinarith)
    nlinarith [sq_nonneg (4*p.1)]
  rw [square,le_max_iff] at l
  rcases l with l|l
  · nlinarith [sq_abs p.1]
  have j := big (show 4 ≤ (4*p.2)^2 by nlinarith [sq_abs p.2])
  nlinarith [sq_nonneg (4*p.1)]

lemma exists_rad (p : D) : ∃ s ∈ Icc (0:ℝ) 4, height p s = 1 := by
  have e : Continuous (height p) := height_cont.comp (continuous_const.prodMk continuous_id)
  exact intermediate_value_Icc (a:=0) (b:=4) (by norm_num) e.continuousOn
    ⟨by rw [rad_zero];norm_num,(rad_max p).le⟩
lemma square_lt {r s : ℝ} (u : 0 ≤ r) (v : r < s) {x : ℝ} (k : x ≠ 0) :
    (r*x)^2 < (s*x)^2 := by
  rw [mul_pow,mul_pow]
  exact mul_lt_mul_of_pos_right (by nlinarith : r^2 < s^2) (sq_pos_of_ne_zero k)

lemma growth {r s : ℝ} (u : 0 ≤ r) (v : r < s) (x : ℝ) :
    rise (r*x) ≤ rise (s*x) ∧ (rise (r*x) = rise (s*x) → rise (s*x) = 0) := by
  by_cases e : x = 0
  · simp [e]
  have j := sub_lt_sub_right (square_lt u v e) 1
  refine ⟨rm j.le,fun k => ?_⟩
  rcases le_or_gt ((s*x)^2-1) 0 with h|h
  · exact off h
  exact absurd k (ramp_lt j h).ne
lemma greater (p : D) {r s : ℝ} (u : 0 ≤ r) (v : r < s) (w : height p r = 1) : 1 < height p s := by
  obtain ⟨a,b⟩ := growth u v p.2
  obtain ⟨c,d⟩ := growth u v (1-‖p‖)
  unfold height at *
  by_contra! k
  by_cases j : p.1 = 0
  · simp only [j,mul_zero] at w k
    linarith [b (by linarith),d (by linarith)]
  linarith [square_lt u v j]
lemma unique_rad (p : D) {r s : ℝ} (u : 0 ≤ r) (v : 0 ≤ s)
    (a : height p r = 1) (b : height p s = 1) : r = s := by
  rcases lt_trichotomy r s with l|l|l
  · exact absurd b (greater p u l a).ne'
  · exact l
  exact absurd a (greater p v l b).ne'

def radius (p : Disc) := (exists_rad p.val).choose
lemma rad_spec (p : Disc) : radius p ∈ Icc (0:ℝ) 4 ∧ height p.val (radius p) = 1 :=
  (exists_rad p.val).choose_spec
lemma rad_pos (p : Disc) : 0 < radius p := by
  refine lt_of_le_of_ne (rad_spec p).1.1 (fun e => ?_)
  have h := (rad_spec p).2
  rw [←e,rad_zero] at h;exact zero_ne_one h

lemma continuous_choice : Continuous radius := by
  let T := ↥(Icc (0:ℝ) 4)
  let S := {q : Disc × T | height q.1.val q.2.val = 1}
  have h : IsClosed S := isClosed_eq (height_cont.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) continuous_const
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace S := isCompact_iff_compactSpace.mp h.isCompact
  let f : C(↥S,Disc) := ⟨fun p => p.val.1,by fun_prop⟩
  have i : Injective f := by
    rintro ⟨⟨x,t⟩,a⟩ ⟨⟨y,u⟩,b⟩ z
    change x = y at z
    subst y
    exact Subtype.ext (Prod.ext rfl (Subtype.ext
      (unique_rad x.val t.property.1 u.property.1 a b)))
  let g (p : Disc) : S := ⟨(p,⟨radius p,(rad_spec p).1⟩),(rad_spec p).2⟩
  have c := (emb i).continuous_iff.mpr (show Continuous (f ∘ g) from continuous_id)
  exact continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp c))
end Example

end BK.Geo.Skin
