import BoundaryKernels.ArchBounds

/-! Two triangles fixed before specifying a word. The old one lies
entirely in the old slit, so can be used before adjoining the generator. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))
variable (e i : Bool) (b : Room O d)

def corner : space O :=
  ⟨vertex d e i,b e _ (vertex_ok j e i).1 (.inl (vertex_ok j e i).2.1.ne)⟩

lemma slope_sign (t : I) (h : (t:ℝ) ≠ 1) :
    above i (segment (vertex d e i) (atEnd j e).val t) := by
  change 0 < s i * lerp t (vertex d e i).1.2 (atEnd j e).val.1.2
  rw [lerp,(base_ok j e).2.1,mul_zero,add_zero,mul_left_comm]
  exact mul_pos (sub_pos.mpr (lt_of_le_of_ne t.2.2 h)) (vertex_ok j e i).2.2

def slope : Path (corner j e i b) (atEnd j e) where
  toFun t := ⟨segment (vertex d e i) (atEnd j e).val t,by
    by_cases ht : (t:ℝ) = 1
    · rw [show t = 1 from Subtype.ext ht,segment1]
      exact (atEnd j e).property
    exact b e _ ((vertex_ok j e i).1.line (base_ok j e).1 t)
      (.inr (slope_sign j e i t ht).ne)⟩
  continuous_toFun := by unfold segment lerp;fun_prop
  source' := Subtype.ext (segment0 _ _)
  target' := Subtype.ext (segment1 _ _)

def bar : Path (corner j e false b) (corner j e true b) where
  toFun t := ⟨segment (vertex d e false) (vertex d e true) t,
    b e _ ((vertex_ok j e false).1.line (vertex_ok j e true).1 t)
      (.inl ((vertex_ok j e false).2.1.line (vertex_ok j e true).2.1 t).ne)⟩
  continuous_toFun := by unfold segment lerp;fun_prop
  source' := Subtype.ext (segment0 _ _)
  target' := Subtype.ext (segment1 _ _)

def triangle := bigon (slope j e false b).symm (bar j e b) (slope j e true b).symm

lemma in_both {x y z : space O} {u : Path x y} {v : Path y z}
    (l : ∀ t, Square d e (u t).val) (r : ∀ t, Square d e (v t).val) :
    ∀ t, Square d e (u.trans v t).val := by
  intro t
  rw [Path.trans_apply]
  split
  · exact l _
  · exact r _

lemma triangle_square (t : I) : Square d e (triangle j e b t).val := by
  have hs (k : Bool) (u : I) : Square d e (slope j e k b u).val :=
    (vertex_ok j e k).1.line (base_ok j e).1 u
  have v (u : I) : Square d e (bar j e b u).val :=
    (vertex_ok j e false).1.line (vertex_ok j e true).1 u
  exact in_both e (u:=(slope j e false b).symm) (v:=(bar j e b).trans
    (slope j e true b).symm.symm) (fun _ => hs false _)
      (in_both e (v:=(slope j e true b).symm.symm) v (fun _ => hs true _)) t

lemma old_in (t : I) : triangle j false b t ∈ U O := by
  have h : (triangle j false b t).val.1.1 ≤ 0+d := (triangle_square j false b t).1.2
  exact Or.inr (Or.inl (show (triangle j false b t).val.1.1 < 1 by linarith [j.small]))

def oldTriangle : Path (far j) (far j) where
  toFun t := ⟨triangle j false b t,old_in j b t⟩
  continuous_toFun := (triangle j false b).continuous.subtype_mk (old_in j b)
  source' := Subtype.ext (triangle j false b).source
  target' := Subtype.ext (triangle j false b).target

lemma old_map : induced (inc (U O)) (far j) (loop (oldTriangle j b)) =
    loop (triangle j false b) := rfl

lemma new_map (h : Old O) : along (route (rail h j)) (loop (triangle j true b)) =
    fresh h j := by
  let v := (leg h j true).map (inc (U O)).continuous
  let z := (through h j).map (inc (V O)).continuous
  have eq : newLoop h j = z.trans (v.trans (rail h j).symm) := by
    unfold newLoop Grid.Crossing.circuit cross
    simp only [Path.trans_symm,Path.symm_symm,Path.map_trans,Path.map_symm]
    rfl
  change route (rail h j) ≫ route ((rail h j).symm.trans (z.trans v.symm.symm)) ≫
    Groupoid.inv (route (rail h j)) = route (newLoop h j)
  rw [eq]
  simp [route_trans,route_symm,Groupoid.inv_eq_inv]

end BK.Geo.Split.Ends
