import BoundaryKernels.GraphEvents
import BoundaryKernels.JoinHomeo
import BoundaryKernels.UnslitWord

/-! Pass from flat to quadratic events, preserving all gluings,
the old boundary and the marking on the induced homomorphism. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Timing
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Split

variable {X : Type} [TopologicalSpace X] (c : Clock X) (s : Cut.Step X)
def beginAt : C(s.A,tilted c s) := (equiv c s : C(↥(Cut.body s),tilted c s)).comp (Cut.beginAt s)
def endAt : C(s.B,tilted c s) := (equiv c s : C(↥(Cut.body s),tilted c s)).comp (Cut.endAt s)

variable {O : Set E} (h : Old O) (a : Cuff.Box (space O))
abbrev start := beginAt birth.toClock (scene h)
abbrev nextMap := endAt birth.toClock (scene h)
abbrev enter := beginAt (saddle a).toClock a.step
abbrev leave := endAt (saddle a).toClock a.step

abbrev joined := Bridge.J (nextMap h) (enter a)
def front : C(↥O,joined h a) := (Bridge.L (nextMap h) (enter a)).comp (start h)
def rear : C(↥a.B,joined h a) := (Bridge.R (nextMap h) (enter a)).comp (leave a)
def moveFirst : stage h a ≃ₜ joined h a :=
  Bridge.transportJ (equiv birth.toClock (scene h)) (equiv (saddle a).toClock a.step)
    (a:=late h) (b:=a.initial) (a':=nextMap h) (b':=enter a) (fun _ => rfl) (fun _ => rfl)
lemma enter_eq (x : O) : moveFirst h a (lower h a x) = front h a x := rfl
lemma leave_eq (x : a.B) : moveFirst h a (upper h a x) = rear h a x := rfl

abbrev folded := Bridge.J (rear h a) (rear h a)
def returnMap : C(↥O,folded h a) := (Bridge.R (rear h a) (rear h a)).comp (front h a)
def moveDouble : double h a ≃ₜ folded h a :=
  Bridge.transportJ (moveFirst h a) (moveFirst h a) (leave_eq h a) (leave_eq h a)
lemma return_eq (x : O) : moveDouble h a (back h a x) = returnMap h a x := by
  change Bridge.R (rear h a) (rear h a) (moveFirst h a (lower h a x)) = _
  rw [enter_eq]
  rfl

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))
abbrev total := Bridge.J i (returnMap h a)
def finalArrow : C(↥O,total h a i) := (Bridge.R i (returnMap h a)).comp (returnMap h a)
def moveCap : closed h a i ≃ₜ total h a i :=
  Bridge.transportJ (Homeomorph.refl Y) (moveDouble h a)
    (a:=i) (a':=i) (fun _ => rfl) (return_eq h a)
theorem boundary_eq (x : O) : moveCap h a i (finalMap h a i x) = finalArrow h a i x := by
  change Bridge.R i (returnMap h a) (moveDouble h a (back h a x)) = _
  rw [return_eq]
  rfl

variable {d : ℝ} (j : Fusion.Gap (space O) d)
abbrev actualMap := induced (finalArrow h a i) (anchorOld h j)
theorem compare_maps : Same (boundaryEnd h j a i) (actualMap h a i j) := by
  let e := moveCap h a i
  let x := anchorOld h j
  let z := finalMap h a i
  have he : (e : C(closed h a i,total h a i)).comp z = finalArrow h a i := ContinuousMap.ext (boundary_eq h a i)
  let d := jump (congrArg (fun u : C(↥O,total h a i) => u x) he)
  let f := MulEquiv.ofBijective _ (homeo_bij e (z x))
  refine ⟨f.trans (along d).symm,fun t => ?_⟩
  rw [MulEquiv.trans_apply]
  exact (along d).symm_apply_eq.mpr ((induced_comp z (e : C(closed h a i,total h a i)) x t).symm.trans
    (coincide he x t).symm)

end BK.Geo.Timing
