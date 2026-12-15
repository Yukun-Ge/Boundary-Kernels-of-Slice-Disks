import BoundaryKernels.SkinSphere

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Round
variable {O : Set E} {A : Set W} {d : C(Disc,W)}
  (h : Trace O A) (δ : ProperDisk A d)

include h δ in
theorem rim_isom [PathConnectedSpace O] : PathConnectedSpace (sphere O) ∧
    ∀ x : O, Bijective (induced (foot O) x) := by
  let f := flatRim h
  let g := sphereHome h δ
  letI := f.surjective.pathConnectedSpace f.continuous
  obtain ⟨pc,v⟩ := restore true δ
  refine ⟨g.surjective.pathConnectedSpace g.continuous,fun x => ?_⟩
  exact chain_bij ((outmap true δ).comp (f : C(↥O,↥(H true A))))
    (g : C(↥(Y true A),↥(sphere O))) x
    (chain_bij _ _ x (homeo_bij f x) (v _)) (homeo_bij g _)

theorem bulk_isom [PathConnectedSpace (outsideSet A)] : PathConnectedSpace (exterior A) ∧
    ∀ x : outsideSet A, Bijective (induced (pushIn δ) x) := by
  let f := flatInside A
  let g := ballHome A
  letI := f.surjective.pathConnectedSpace f.continuous
  obtain ⟨pc,v⟩ := restore false δ
  refine ⟨g.surjective.pathConnectedSpace g.continuous,fun x => ?_⟩
  exact chain_bij ((outmap false δ).comp (f : C(↥(outsideSet A),↥(H false A))))
    (g : C(↥(Y false A),↥(exterior A))) x
    (chain_bij _ _ x (homeo_bij f x) (v _)) (homeo_bij g _)

variable (h₀ : Old O) [PathConnectedSpace O] {r : ℝ}
    (j : Fusion.Gap (space O) r) (m : Design O) (c : Cap O)
include h₀ j in
theorem body_pc [PathConnectedSpace c.openPart] : PathConnectedSpace (body m c) := by
  letI := stage_pc h₀ j m.a
  letI := Bridge.joint (upper h₀ m.a) (upper h₀ m.a) m.a.top
  letI := Bridge.joint c.initial (Split.back h₀ m.a) (anchorOld h₀ j)
  exact (overall h₀ m c).surjective.pathConnectedSpace (overall h₀ m c).continuous

def outputCap : Cap O where
  core := removed m.c m.a c
  trace x := by
    have k := Round.original m c x
    change (0 ≤ (0:ℝ) ∧ (x,(0:ℝ)) ∉ removed m.c m.a c) ↔ _ at k
    exact (and_iff_right le_rfl).symm.trans k

omit [PathConnectedSpace O] in
lemma as_cap {d : C(Disc,W)} (s : Surface m c d) :
    ∃ e : C(Disc,W), ProperDisk (outputCap m c).core e ∧
       ∀ x : Rim, e (bd x) = d (bd x) := s.2.2.2.1

end Ball

end BK.Geo.Skin
