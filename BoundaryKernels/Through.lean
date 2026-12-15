import BoundaryKernels.Surgery
import BoundaryKernels.Carried

/-! Concatenate the two literal product complements by a collar on
the split level. Record the lower map and prove that the upper inclusion
of the surgered link complement is onto. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable (a : Cuff.Box (space O))

abbrev stage := Bridge.J (late h) a.initial
def lower : C(↥O,stage h a) := (Bridge.L (late h) a.initial).comp (early h)
abbrev sideIn := Bridge.R (late h) a.initial
def upper : C(↥a.B,stage h a) := (sideIn h a).comp a.final
abbrev anchorOld := forget O (o h j)
abbrev leftAt := induced (lower h a) (anchorOld h j)
abbrev rightAt := induced a.initial (o h j).val
abbrev via := induced (sideIn h a) (a.initial (o h j).val)

def run : C(I × ↥(U O),ext h) :=
  ⟨fun u => ⟨(u.2.val.val,u.1),Or.inl (clearHomeo O u.2).property⟩,by fun_prop⟩

variable [PathConnectedSpace O]
include h j in
theorem saddle_pc : PathConnectedSpace a.exterior := by
  letI := pc_new h j
  exact a.handle.1
include j in
theorem stage_pc : PathConnectedSpace (stage h a) := by
  letI := connected_ext h j
  letI := saddle_pc h j a
  exact Bridge.joint _ _ (o h j).val

theorem seam_iso :
    Function.Bijective (via h j a) ∧
    ∃ d : Pi1 (lower h a (anchorOld h j)) ≃* Pi1 (sideIn h a (a.initial (o h j).val)),
    ∀ t, d (leftAt h j a (induced (forget O) (o h j) t)) =
      via h j a (rightAt h j a (add h j t)) := by
  letI := pc_new h j
  letI := connected_ext h j
  letI := saddle_pc h j a
  letI : PathConnectedSpace (scene h).B := pc_new h j
  letI := stage_pc h j a
  let x := o h j
  obtain ⟨e,d,f,g⟩ := Bridge.join (late h) a.initial x.val
  have eq : via h j a = e.toMonoidHom.comp (Push.right (born h j) (rightAt h j a)) :=
    MonoidHom.ext fun t => (g t).symm
  have bij : Function.Bijective (via h j a) := by
    rw [eq]
    exact e.bijective.comp (Cut.rightIso _ _ (event h j).1)
  let l := Bridge.L (late h) a.initial
  let H := l.comp (run h)
  let u := (lower h a).comp (forget O)
  let v := l.comp ((late h).comp (inc (U O)))
  let p : Path (u x) (v x) := ⟨⟨fun t => H (t,x),by fun_prop⟩,rfl,rfl⟩
  refine ⟨bij,(along (route p)).symm.trans d,fun t => ?_⟩
  have b := Bridge.natural u v H (fun _ => rfl) (fun _ => rfl) x p (fun _ => rfl) t
  have c : (along (route p)).symm (induced u x t) = induced v x t :=
    (along (route p)).symm_apply_eq.mpr b.symm
  unfold u v at c
  rw [induced_comp,induced_comp,induced_comp] at c
  exact (congrArg d c).trans (((f _).symm.trans (congrArg e (Push.glue _ _ _))).trans (g _))

include j in
theorem upper_onto : Function.Surjective (induced (upper h a) a.top) := by
  letI := pc_new h j
  letI := saddle_pc h j a
  exact surj_comp _ _ _ a.handle.2.2.2
    (move_surj (sideIn h a) (based _ (a.initial (o h j).val)) (seam_iso h j a).1.2)

end BK.Geo.Split
