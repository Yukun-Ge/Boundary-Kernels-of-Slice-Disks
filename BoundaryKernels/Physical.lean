import BoundaryKernels.ForwardMovie
import BoundaryKernels.FreeFace

/-! Put the reflected copy in [4,7], so the free boundary is at
time 0 and the cap goes on the other end, at time 7. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
def reflect : W ≃ₜ W where
  toFun x := (x.1,7-x.2)
  invFun x := (x.1,7-x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable (c : Size) (w : Width) {O : Set E} (h : Old O) (a : Box (space O))
def mirror : Stack (upper h a) (upper h a) where
  l := traceMap c w h a
  r := (reflect : C(W,W)).comp (traceMap c w h a)
  j := finishMark c w a
  s := 3
  el := (run c w h a).embedded
  er := reflect.isEmbedding.comp (run c w h a).embedded
  ej := me _ _
  left x := (duration c w h a x).2
  right x := by
    change 3+1 ≤ 7-(traceMap c w h a x).2
    linarith [(duration c w h a x).2]
  endL := mark₃ c w h a
  endR x := by
    change reflect (traceMap c w h a (upper h a x)) = _
    rw [mark₃];norm_num [reflect,finishMark,mark]
  allL := upper_full c w h a
  allR x e := by
    change 7-(traceMap c w h a x).2 = 3+1 at e
    exact upper_full c w h a x (by linarith)
abbrev movie := (mirror c w h a).put
def spaceTime : Set W := range (movie c w h a)
def realization : double h a ≃ₜ spaceTime c w h a := (mirror c w h a).embedded.toHomeomorph

lemma zero_face (x : O) : movie c w h a (frontFace h a x) = (x.val,0) :=
  (mirror c w h a).pl (lower h a x) |>.trans (mark₀ c w h a x)
lemma cap_face (x : O) : movie c w h a (back h a x) = (x.val,7) := by
  refine ((mirror c w h a).pr (lower h a x)).trans ?_
  change reflect (traceMap c w h a (lower h a x)) = _
  rw [mark₀];simp [reflect]

def zeroMap : C(↥O,↥(spaceTime c w h a)) where
  toFun x := ⟨(x.val,0),frontFace h a x,zero_face c w h a x⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
def capMap : C(↥O,↥(spaceTime c w h a)) where
  toFun x := ⟨(x.val,7),back h a x,cap_face c w h a x⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
lemma emb₀ (x : O) : realization c w h a (frontFace h a x) = zeroMap c w h a x :=
  Subtype.ext (zero_face c w h a x)
lemma emb₇ (x : O) : realization c w h a (back h a x) = capMap c w h a x :=
  Subtype.ext (cap_face c w h a x)

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))
abbrev filled := Bridge.J i (capMap c w h a)
def exposed : C(↥O,filled c w h a i) :=
  (Bridge.R i (capMap c w h a)).comp (zeroMap c w h a)
def transport : closed h a i ≃ₜ filled c w h a i :=
  Bridge.transportJ (Homeomorph.refl Y) (realization c w h a)
    (a:=i) (a':=i) (fun _ => rfl) (emb₇ c w h a)
theorem visible (x : O) :
    transport c w h a i (freeMap h a i x) = exposed c w h a i x := by
  change Bridge.R i (capMap c w h a) (realization c w h a (frontFace h a x)) = _
  rw [emb₀];rfl
variable {d : ℝ} (j : Fusion.Gap (space O) d)
abbrev arrow := induced (exposed c w h a i) (anchorOld h j)
theorem compare_free : Same (freeEnd h j a i) (arrow c w h a i j) := by
  let e := transport c w h a i
  let x := anchorOld h j
  let z := freeMap h a i
  have he : (e : C(closed h a i,filled c w h a i)).comp z = exposed c w h a i :=
    ContinuousMap.ext (visible c w h a i)
  let r := jump (congrArg (fun u : C(↥O,filled c w h a i) => u x) he)
  let f := MulEquiv.ofBijective _ (homeo_bij e (z x))
  refine ⟨f.trans (along r).symm,fun t => ?_⟩
  rw [MulEquiv.trans_apply]
  exact (along r).symm_apply_eq.mpr ((induced_comp z (e : C(closed h a i,filled c w h a i))
    x t).symm.trans (coincide he x t).symm)

theorem compare [PathConnectedSpace O] :
    Same (boundaryEnd h j a i) (arrow c w h a i j) :=
  (same_free h j a i).chain (compare_free c w h a i j)
end BK.Geo.Round
