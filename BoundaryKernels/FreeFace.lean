import BoundaryKernels.Quadratic

/-! On the double the cap attaches along the R copy. The remaining
boundary is in the L copy. Compare the two based maps after inclusion
in an arbitrary target, using a path whose fold is the constant class. -/
noncomputable section
open Set CategoryTheory
open scoped unitInterval
namespace BK.Geo.Bridge
open Grid
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
variable {K U Z : Type} [TopologicalSpace K] [TopologicalSpace U] [TopologicalSpace Z]
  (b : C(K,U)) (y : U)

lemma folded_R (v : Pi1 y) :
    induced (fold b) (R b b y) (induced (R b b) y v) = v := by
  obtain ⟨p,rfl⟩ := loop_rep v
  rfl
lemma folded_L (v : Pi1 y) :
    induced (fold b) (L b b y) (induced (L b b) y v) = v := by
  obtain ⟨p,rfl⟩ := loop_rep v
  rfl

lemma flat_route (p : Route (R b b y) (L b b y)) :
    ∃ s : Route (R b b y) (L b b y), travel (fold b) s = (𝟙 (FundamentalGroupoid.mk y)) := by
  let v : Pi1 y := travel (fold b) p
  let q : Route (R b b y) (R b b y) := induced (R b b) y v⁻¹
  refine ⟨q ≫ p,?_⟩
  rw [travel_trans]
  have k : travel (fold b) q = (v⁻¹ : Pi1 y) := folded_R b y _
  exact (congrArg (fun l : Pi1 y => l * v) k).trans (inv_mul_cancel v)

variable [PathConnectedSpace U] [PathConnectedSpace K]

theorem opposite (z : K) (onto : Function.Surjective (induced b z)) :
    ∃ s : Route (R b b y) (L b b y),
      travel (fold b) s = (𝟙 (FundamentalGroupoid.mk y)) ∧
      ∀ v, along s (induced (L b b) y v) = induced (R b b) y v := by
  letI := joint b b z
  obtain ⟨s,hs⟩ := flat_route b y (based _ _)
  have inj : Function.Injective (induced (fold b) (R b b y)) := by
    intro u v h
    obtain ⟨r,rfl⟩ := (reflected b z onto y).2 u
    obtain ⟨t,rfl⟩ := (reflected b z onto y).2 v
    rw [folded_R,folded_R] at h
    exact congrArg _ h
  refine ⟨s,hs,fun v => inj ?_⟩
  rw [along_map,folded_L,folded_R,hs]
  exact along_jump v

theorem both_faces {O : Type} [TopologicalSpace O] (z : K)
    (onto : Function.Surjective (induced b z)) (f : C(O,U)) (g : C(J b b,Z)) (x : O) :
    ∃ p : Route (g (R b b (f x))) (g (L b b (f x))),
      ∀ t, along p (induced (g.comp ((L b b).comp f)) x t) =
        induced (g.comp ((R b b).comp f)) x t := by
  obtain ⟨s,_,hs⟩ := opposite b (f x) z onto
  refine ⟨travel g s,fun t => ?_⟩
  rw [induced_comp,induced_comp,induced_comp,induced_comp]
  exact (along_map g s _).symm.trans (congrArg (induced g _) (hs _))

end BK.Geo.Bridge

namespace BK.Geo.Split
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
  (a : Cuff.Box (space O)) {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))

def frontFace := (Bridge.L (upper h a) (upper h a)).comp (lower h a)
def freeMap := (Bridge.R i (back h a)).comp (frontFace h a)
abbrev freeEnd := induced (freeMap h a i) (anchorOld h j)

variable [PathConnectedSpace O]
theorem boundary_path :
    ∃ p : Route (finalMap h a i (anchorOld h j)) (freeMap h a i (anchorOld h j)),
      ∀ t, along p (freeEnd h j a i t) = boundaryEnd h j a i t := by
  letI := pc_new h j
  letI := a.handle.2.1
  letI := stage_pc h j a
  exact Bridge.both_faces (upper h a) a.top (upper_onto h j a)
    (lower h a) (Bridge.R i (back h a)) (anchorOld h j)

theorem same_free : Same (boundaryEnd h j a i) (freeEnd h j a i) := by
  obtain ⟨p,hp⟩ := boundary_path h j a i
  exact ⟨(along p).symm,fun t => (along p).symm_apply_eq.mpr (hp t).symm⟩

end BK.Geo.Split
