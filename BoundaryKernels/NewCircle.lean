import BoundaryKernels.Rectangle

/-! A meridian linking the new rectangular component, with explicit legs.
The near-side vertex is exactly the right inner endpoint of the band. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

def near : U O := ⟨Fusion.stop j,Or.inr (Or.inl (show 1-d < 1 by linarith [j.pos]))⟩
def far : U O := ⟨Fusion.start j,Or.inr (Or.inl (show d < 1 by linarith [j.small]))⟩

include j in
lemma legOk (i : Bool) (t : I) :
    Side (segment (endP d i) (Fusion.line (1-d)) t) ∧
    Clear (segment (endP d i) (Fusion.line (1-d)) t) := by
  have l : 1/2 < 1+d := by linarith [j.pos]
  have r : 1/2 < 1-d := by linarith [j.small]
  refine ⟨pos l r t,?_⟩
  by_cases e : (t:ℝ) = 1
  · rw [show t = 1 from Subtype.ext e,segment1]
    exact (near j).property
  left
  change lerp t (endP d i).1.2 0 ≠ 0
  rw [lerp,mul_zero,add_zero]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm e)) (ey j i)

def leg (i : Bool) : Path (lhs _ _ ((feet h j).root i)) (near j) where
  toFun t := ⟨⟨_,h.empty _ (legOk j i t).1,Or.inl (legOk j i t).2⟩,(legOk j i t).2⟩
  continuous_toFun := by unfold segment lerp;fun_prop
  source' := Subtype.ext (Subtype.ext (segment0 _ _))
  target' := Subtype.ext (Subtype.ext (segment1 _ _))

def through : Path (rhs _ _ ((feet h j).root false)) (rhs _ _ ((feet h j).root true)) where
  toFun t := (window h).symm ⟨_,panelLine (ep j false) (ep j true) t⟩
  continuous_toFun := by
    apply (window h).symm.continuous.comp
    unfold segment lerp
    fun_prop
  source' := Subtype.ext (Subtype.ext (segment0 _ _))
  target' := Subtype.ext (Subtype.ext (segment1 _ _))

def cross : Crossing (U O) (V O) :=
  ⟨feet h j,(leg h j false).trans (leg h j true).symm,through h j⟩

abbrev o := lhs _ _ (cross h j).start
abbrev newLoop := (cross h j).circuit
abbrev fresh := (cross h j).generator
abbrev add := induced (inc (U O)) (o h j)
abbrev identify := substitute (add h j) (fresh h j)

theorem birth [PathConnectedSpace O] : Birth (add h j) (fresh h j) ∧
    Determines (add h j) (fresh h j) := by
  letI := pc h
  letI := sc h
  exact ⟨(cross h j).birth atlas,fun _ _ _ _ => Crossing.Free.unique (cross h j) atlas _ _⟩

theorem free_product [PathConnectedSpace O] : Function.Bijective (identify h j) :=
  free_iso _ _ (birth h j).1 (birth h j).2

include h j in
theorem pc_new [PathConnectedSpace O] : PathConnectedSpace (space O) := by
  letI := pc h
  letI := sc h
  exact connected_join atlas (cross h j).start
end BK.Geo.Split
