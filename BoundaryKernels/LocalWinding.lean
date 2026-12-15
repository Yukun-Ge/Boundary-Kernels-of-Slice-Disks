import BoundaryKernels.OneTurn

/-! In oriented normal coordinates both triangles are literally the
same primitive loop. The transverse x axis reverses at the new edge. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))
variable (b : Room O d) (e : Bool)
def localCoord (e : Bool) (p : E) : E :=
  if e then ((1-p.1.1,p.1.2),p.2) else p

lemma local_line (p q : E) (t : I) :
    localCoord e (segment p q t) = segment (localCoord e p) (localCoord e q) t := by
  cases e
  · rfl
  · simp [localCoord,segment,lerp];ring

lemma local_axis : localCoord e (atEnd j e).val = Fusion.line d := by
  cases e <;> simp [localCoord,atEnd,Fusion.start,Fusion.stop,Fusion.line]
lemma local_vertex (i : Bool) : localCoord e (vertex d e i) = vertex d false i := by
  cases e <;> simp [localCoord,vertex]

variable {x y z : space O} {u v w : axisFree}
def Reads (p : Path x y) (q : Path u v) := ∀ t, localCoord e (p t).val = (q t).val
lemma Reads.rev {e : Bool} {p : Path x y} {q : Path u v} (k : Reads e p q) :
    Reads e p.symm q.symm := fun _ => k _
lemma Reads.join {e : Bool} {p : Path x y} {q : Path u v} {p' : Path y z} {q' : Path v w}
    (k : Reads e p q) (l : Reads e p' q') : Reads e (p.trans p') (q.trans q') := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact k _
  · exact l _

lemma reads_triangle : Reads e (triangle j e b) (Axis.standard j.pos) := by
  have h (i : Bool) : Reads e (slope j e i b) (Axis.sl j.pos i) := by
    intro t
    change localCoord e (segment (vertex d e i) (atEnd j e).val t) =
      segment (vertex d false i) (Fusion.line d) t
    rw [local_line,local_axis,local_vertex]
  have m : Reads e (bar j e b) (Axis.acrossPath j.pos) := by
    intro t
    change localCoord e (segment (vertex d e false) (vertex d e true) t) =
      segment (vertex d false false) (vertex d false true) t
    rw [local_line,local_vertex,local_vertex]
  exact (h false).rev.join (m.join (h true).rev.rev)

theorem unit_winding :
    ∃ (p : Path (Axis.point j.pos) (Axis.point j.pos)) (f : Pi1 (Axis.point j.pos) ≃* Multiplicative ℤ),
      (∀ e, Reads e (triangle j e b) p) ∧ f (loop p) = Multiplicative.ofAdd (1:ℤ) := by
  obtain ⟨f,hf⟩ := Axis.once j.pos
  exact ⟨Axis.standard j.pos,f,reads_triangle j b,hf⟩

end BK.Geo.Split.Ends

namespace BK.Geo.Split
open Arc Ends Grid Prescribe
variable {d : ℝ} (j : Fusion.Gap (space axisFree) d) (b : Room axisFree d)
  (A : Path (o axisOld j) (far j))

theorem axis_generator :
    ∃ f : Pi1 (anchorOld axisOld j) ≃* Multiplicative ℤ,
      f (peripheral axisOld j b A) = Multiplicative.ofAdd (1:ℤ) := by
  obtain ⟨f,hf⟩ := Axis.once j.pos
  have eq : (oldTriangle j b).map (forget axisFree).continuous = Axis.standard j.pos := by
    apply Path.ext
    funext t
    exact Subtype.ext (reads_triangle j b false t)
  let p := travel (forget axisFree) (route A)
  refine ⟨(along p).symm.trans f,?_⟩
  rw [MulEquiv.trans_apply,peripheral,meridian,mu,along_map]
  have el : induced (forget axisFree) (far j) (loop (oldTriangle j b)) =
      loop (Axis.standard j.pos) := congrArg loop eq
  rw [el]
  exact (congrArg f ((along p).symm_apply_apply _)).trans hf

theorem axis_meridian : Nonempty (Meridian (peripheral axisOld j b A)) := by
  obtain ⟨f,hf⟩ := axis_generator j b A
  refine ⟨⟨f.toMonoidHom,hf,?_⟩⟩
  apply top_unique
  intro x _
  have e : peripheral axisOld j b A ^ (f x).toAdd = x := by
    apply f.injective
    rw [map_zpow,hf]
    apply Multiplicative.toAdd.injective
    simp
  rw [←e]
  exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) _

end BK.Geo.Split
