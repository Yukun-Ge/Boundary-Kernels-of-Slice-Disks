import BoundaryKernels.HalfChart

/-! Read the two parts of the actual contour in the appropriate
half-charts. Both begin at the chosen inner endpoint of the core. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {Ω : Set E} (a : Cuff.Box Ω) (e i : Bool)

abbrev tip := a.link (Normal.centre 0 (s e) (nz e)).val
abbrev port := a.link (Normal.mark 0 i).val

def spoke : Path (tip a e) (port a i) :=
  ((Normal.ray 0 (s e) (nz e)
    ⟨(Normal.mark 0 i).val,Or.inl (nz i)⟩).map (inc _).continuous).map a.link.continuous

lemma tip_eq : (tip a e).val = a.q ((2*s e,0),0) := by
  change a.q ((Cuff.inflate (s e) 0,0),0) = _
  cases e <;> norm_num [s,Cuff.inflate]

lemma spoke_in : Within a i (spoke a e i) := by
  intro t
  let v : E := ((Cuff.inflate ((1-(t:ℝ))*s e + t*0) ((1-(t:ℝ))*0 + t*s i),
    (1-(t:ℝ))*0 + t*s i),0)
  have h : a.q v = (spoke a e i t).val := rfl
  refine ⟨v,⟨?_,(a.links _).mp (h.symm ▸ (spoke a e i t).property)⟩,h⟩
  change 0 ≤ s i * ((1-(t:ℝ))*0 + t*s i)
  rw [mul_zero,zero_add,mul_left_comm,ss,mul_one]
  exact t.2.1

lemma vertical_in : Within a i (a.vertical i) := by
  intro t
  refine ⟨((0,lerp t (s i) 0),0),⟨?_,Or.inr Cuff.inside⟩,rfl⟩
  change 0 ≤ s i * lerp t (s i) 0
  rw [lerp,mul_zero,add_zero,mul_left_comm,ss,mul_one]
  exact sub_nonneg.mpr t.2.2

variable {x : Ω} (l : Path x a.centre)
def wing : Path x (tip a e) := (l.trans (a.vertical i).symm).trans (spoke a e i).symm
lemma wing_in (hl : Within a i l) : Within a i (wing a e i l) :=
  concatenate _ _ (concatenate _ _ hl (reverse _ _ (vertical_in a i)))
    (reverse _ _ (spoke_in a e i))

def around : Pi1 a.centre := if e then a.rightLoop else a.leftLoop

lemma around_eq : around a e =
    loop ((a.vertical false).symm.trans
      (((spoke a e false).symm.trans (spoke a e true)).trans (a.vertical true))) := by
  cases e
  · change a.leftLoop = _
    unfold Cuff.Box.leftLoop Cuff.Box.leftPath Cuff.Box.diamond Normal.diamond
    simp only [Path.map_trans,Path.map_symm]
    rfl
  · change a.rightLoop = _
    unfold Cuff.Box.rightLoop Cuff.Box.rightPath Cuff.Box.diamond Normal.diamond
    simp only [Path.map_trans,Path.map_symm]
    rfl

theorem wings : along (route l) (around a e) =
    loop ((wing a e false l).trans (wing a e true l).symm) := by
  rw [around_eq]
  change route l ≫ route _ ≫ Groupoid.inv (route l) = route _
  simp [wing,route_symm,route_trans,Groupoid.inv_eq_inv]

end BK.Geo.Split.Ends
