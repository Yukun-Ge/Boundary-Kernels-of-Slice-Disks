import BoundaryKernels.AxisCover

/-! The standard triangle is primitive in the fundamental group
of the complement of a line, for every positive radius. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
namespace Axis
variable {d : ℝ} (hd : 0 < d)
def point : axisFree := ⟨Fusion.line d,Or.inl hd.ne'⟩
def inside : cut 1 := ⟨point hd,Or.inr (by change 0 < 1*d;simpa using hd)⟩

include hd in
lemma slope_in (i : Bool) (t : I) :
    (segment (vertex d false i) (Fusion.line d) t).1.2 ≠ 0 ∨
    0 < 1*(segment (vertex d false i) (Fusion.line d) t).1.1 := by
  by_cases ht : (t:ℝ) = 1
  · rw [show t = 1 from Subtype.ext ht,segment1]
    right;change 0 < 1*d;simpa using hd
  left
  change lerp t (if i then d else -d) 0 ≠ 0
  rw [lerp,mul_zero,add_zero]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) (by cases i <;> simp [hd.ne'])

def path (i : Bool) : Path (lhs _ _ (root hd i)) (inside hd) where
  toFun t := ⟨⟨_,(slope_in hd i t).elim Or.inr (fun h => Or.inl (right_ne_zero_of_mul h.ne'))⟩,
    slope_in hd i t⟩
  continuous_toFun := by unfold segment lerp;fun_prop
  source' := Subtype.ext (Subtype.ext (segment0 _ _))
  target' := Subtype.ext (Subtype.ext (segment1 _ _))

include hd in
lemma across (t : I) :
    (segment (vertex d false false) (vertex d false true) t).1.1 < 0 :=
  neg (neg_lt_zero.mpr hd) (neg_lt_zero.mpr hd) t

def bridge : Path (rhs _ _ (root hd false)) (rhs _ _ (root hd true)) where
  toFun t := ⟨⟨_,Or.inl (across hd t).ne⟩,
    Or.inr (show 0 < (-1:ℝ)*(segment (vertex d false false) (vertex d false true) t).1.1
      by linarith [across hd t])⟩
  continuous_toFun := by unfold segment lerp;fun_prop
  source' := Subtype.ext (Subtype.ext (segment0 _ _))
  target' := Subtype.ext (Subtype.ext (segment1 _ _))

def belt : Belt axisFree where
  A := cut 1
  B := cut (-1)
  cover := cover
  left := simple 1 one_ne_zero
  right := simple (-1) (by norm_num)
  arcs := ⟨feet hd,(path hd false).trans (path hd true).symm,bridge hd⟩

abbrev sl (i : Bool) := (path hd i).map (inc (cut 1)).continuous
abbrev acrossPath := (bridge hd).map (inc (cut (-1))).continuous
def standard : Path (point hd) (point hd) :=
  bigon (sl hd false).symm (acrossPath hd) (sl hd true).symm

theorem normalize : along (route (sl hd false)) (loop (standard hd)) =
    (belt hd).arcs.generator := by
  have eq : (belt hd).arcs.circuit = (acrossPath hd).trans
      ((sl hd true).trans (sl hd false).symm) := by
    unfold belt Grid.Crossing.circuit
    simp only [Path.trans_symm,Path.symm_symm,Path.map_trans,Path.map_symm]
  change route (sl hd false) ≫ route (standard hd) ≫ Groupoid.inv (route (sl hd false)) =
    route (belt hd).arcs.circuit
  rw [eq]
  simp only [standard,bigon,route_trans,route_symm]
  simp [Groupoid.inv_eq_inv]

theorem once : ∃ f : Pi1 (point hd) ≃* Multiplicative ℤ,
    f (loop (standard hd)) = Multiplicative.ofAdd (1:ℤ) := by
  obtain ⟨e,he⟩ := (belt hd).integer
  refine ⟨(along (route (sl hd false))).trans e,?_⟩
  exact (congrArg e (normalize hd)).trans he

end Axis
end BK.Geo.Split.Ends
