import BoundaryKernels.Squeeze

/-! Straighten the strip to the standard local box, simultaneously
controlling its width and the complement of the two attaching edges. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Topology unitInterval
namespace BK.Geo.Tubular
open Arc

variable {ε r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (h : r < ε)
include hr hr' h in
lemma bound (x : ℝ) : |reduce r x| < ε := by
  have d : |trim r x| < 2 := by
    have a := abs_le.mpr (pinBound x)
    have b := near_pin hr x
    have c := abs_add_le (trim r x-pin x) (pin x)
    rw [sub_add_cancel] at c
    linarith
  rw [reduce,abs_mul,abs_of_pos (by positivity : 0 < r/3)]
  linarith [mul_lt_mul_of_pos_left d hr]

include hr hr' h in
lemma within (p : E) : fit r p ∈ Metric.thickening ε axisSet := by
  let t := (pin p.1.1 + 1)/2
  obtain ⟨a,b⟩ := pinBound p.1.1
  have ht : t ∈ Icc (0:ℝ) 1 := by unfold t; constructor <;> linarith
  refine Metric.mem_thickening_iff.mpr ⟨_,⟨t,ht,rfl⟩,?_⟩
  change dist ((stretch r p.1.1,reduce r p.1.2),reduce r p.2) ((t,0),0) < ε
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
  refine ⟨⟨?_,bound hr hr' h _⟩,bound hr hr' h _⟩
  have e : stretch r p.1.1 - t = (trim r p.1.1-pin p.1.1)/2 := by
    unfold t stretch;ring
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [near_pin hr p.1.1]

lemma square (f : ℝ → E) {x z : ℝ} (hx : x ∈ Icc (-1) 1) (hz : z ∈ Icc (-1) 1) :
    (coord f ∘ fit r) ((x,0),z) = sheet f ((x+1)/2,r/3*z) := by
  change coord f ((stretch r x,reduce r 0),reduce r z) = _
  rw [stretch,reduce,reduce,fixed hx,tz,fixed hz,mul_zero,atSheet]

variable {Ω : Set E} {f : ℝ → E}
def Carries (a : Cuff.Box Ω) (f : ℝ → E) (u : ℝ) :=
  ∀ x z : ℝ, x ∈ Icc (-1) 1 → z ∈ Icc (-1) 1 →
    a.q ((x,0),z) = sheet f ((x+1)/2,u*z)

theorem install_controlled (g : Spine Ω f) (hs : Fusion.Straight Ω) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Cuff.Box Ω) (r : ℝ), 0 < r ∧ r ≤ w ∧
      a.q = coord f ∘ fit r ∧ Carries a f (r/3) := by
  obtain ⟨δ,hδ,hb⟩ := tube g hs
  let r := min (min 1 w) (δ/2)
  have hr : 0 < r := by unfold r; positivity
  have h1 : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h2 : r ≤ w := (min_le_left ..).trans (min_le_right ..)
  have h3 : r < δ := (min_le_right ..).trans_lt (half_lt_self hδ)
  have u := within hr h1 h3
  have P (x y : E) := hb _ (u x) _ (u y)
  have c := embed hr
  have e : IsOpenEmbedding (coord f ∘ fit r) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((smooth g.smooth).continuous.comp c.continuous)
      (fun x y eq => c.injective ((P x y).2.2 eq)) ?_
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    rw [←map_map,c.map_nhds_eq,(P x x).2.1]
    exact le_rfl
  let a : Cuff.Box Ω := ⟨_,e,hs.interior,fun x => (P x x).1.trans (correct hr x)⟩
  exact ⟨a,r,hr,h2,rfl,fun _ _ hx hz => square f hx hz⟩

theorem install (g : Spine Ω f) (hs : Fusion.Straight Ω) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Cuff.Box Ω) (u : ℝ), 0 < u ∧ u ≤ w ∧ Carries a f u := by
  obtain ⟨a,r,hr,le,_,c⟩ := install_controlled g hs hw
  exact ⟨a,r/3,by positivity,by linarith,c⟩
end BK.Geo.Tubular
