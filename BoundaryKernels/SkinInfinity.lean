import BoundaryKernels.SkinOverlap

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Grid

lemma add_point {X : Type} [TopologicalSpace X] {L V : Set X}
    [PathConnectedSpace L] [SimplyConnectedSpace V] [PathConnectedSpace (↥(L ∩ V))]
    (k : OpenPair L V) (z : ↥(L ∩ V)) (j : ∀ a : Pi1 z, a = 1)
    (x : L) : Bijective (induced (inc L) x) := by
  have t : (out z).ker ≤ ⊥ := kernel_le k z (fun a => by rw [j a,map_one];exact Subgroup.one_mem _)
  have a := (MonoidHom.ker_eq_bot_iff _).mp (le_bot_iff.mp t)
  let p := based x (lhs _ _ z)
  refine ⟨?_,move_surj (inc L) p (vanKampen k z).1⟩
  intro u v
  obtain ⟨m,rfl⟩ := (along p).surjective u
  obtain ⟨n,rfl⟩ := (along p).surjective v
  rw [along_map,along_map]
  exact fun h => congrArg (along p) (a ((along _).injective h))

variable {A : Set W} {d : C(Disc,W)} (b : Bool)

theorem restore (δ : ProperDisk A d) [PathConnectedSpace (H b A)] :
    PathConnectedSpace (Y b A) ∧ ∀ x : H b A, Bijective (induced (outmap b δ) x) := by
  obtain ⟨r,k,s⟩ := radius_exists δ
  let f := stereographic b δ
  let g := capMeet b s
  letI := f.surjective.pathConnectedSpace f.continuous
  letI := patch_contract b k
  letI := (capChart b s).contractibleSpace
  obtain ⟨pc,t⟩ := punctured b k
  letI := g.symm.surjective.pathConnectedSpace g.symm.continuous
  let z := Classical.arbitrary ↥(omitPole b A ∩ V b A r)
  have e (a : Pi1 z) : a = 1 := by
    apply (homeo_bij g z).1
    rw [map_one]
    exact t _ _
  refine ⟨connected_join (op b A k) z,fun x => ?_⟩
  have j := add_point (op b A k) z e (f x)
  have a : induced (outmap b δ) x =
      (induced (inc (omitPole b A)) (f x)).comp (induced (f : C(↥(H b A),↥(omitPole b A))) x) :=
    MonoidHom.ext (induced_comp _ _ _)
  rw [a]
  exact j.comp (homeo_bij f _)

lemma chain_bij {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (a : Bijective (induced f x))
    (j : Bijective (induced g (f x))) : Bijective (induced (g.comp f) x) := by
  rw [show induced (g.comp f) x = (induced g (f x)).comp (induced f x) from
    MonoidHom.ext (induced_comp _ _ _)]
  exact j.comp a

end Ball

end BK.Geo.Skin
