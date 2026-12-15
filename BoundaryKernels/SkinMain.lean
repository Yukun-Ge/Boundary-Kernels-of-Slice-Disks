import BoundaryKernels.SkinData

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Split.Ends Grid Round Monoid.Coprod
attribute [local instance] Seed.conn
set_option maxHeartbeats 3000000

/-- A single design works for all collared input disks with the specified trace.
Both vertical group maps use the full ball. The left isomorphism is prescribed. -/
theorem realization {O : Set E} (h : Old O) [PathConnectedSpace O] :
    ∃ (r : ℝ) (j : Fusion.Gap (space O) r) (b : Room O r)
      (A : Path (Split.o h j) (Split.far j)),
    ∀ w : Attach.Pre (Pi1 (anchorOld h j)), ∃ m : Design O,
    ∀ X : Seed O, ∃ Z : Seed O, Realizes h m X.c j b A w ∧ Seed.Construction X Z m ∧
      RegularDisk O X.locus X.disk ∧ PathConnectedSpace (sphere O) ∧
      (let x := anchorOld h j
       let f := X.raw x
       let B := cap f w
       let R := Attach.fresh * B * (inl (f (peripheral h j b A)))⁻¹ * B⁻¹
       ∃ (α : Pi1 x ≃* Pi1 (foot O x))
         (Φ : presented R ≃* Pi1 (Z.edgeMap (foot O x))),
         (∀ t, α t = induced (foot O) x t) ∧
         (∀ t, X.bulk x (f t) = X.arrow x (α t)) ∧
         (∀ y, Φ (old R ((X.bulk x).symm (X.arrow x y))) = Z.arrow x y)) := by
  obtain ⟨r,j,b,A,L⟩ := half_space h
  refine ⟨r,j,b,A,fun w => ?_⟩
  obtain ⟨m,H⟩ := L w
  refine ⟨m,fun X => ?_⟩
  obtain ⟨Rz,S,F⟩ := H X.c X.d X.good
  let Z := X.produce h j m S
  refine ⟨Z,Rz,X.built h j m S,X.regular,(rim_isom X.c.trace X.good.1).1,?_⟩
  intro x f B R
  obtain ⟨φ,k⟩ := F
  let α := MulEquiv.ofBijective _ (common X x)
  refine ⟨α,φ.trans (Z.bulk x),fun _ => rfl,X.triangle x,?_⟩
  intro y
  obtain ⟨t,rfl⟩ := α.surjective y
  have l : X.arrow x (α t) = X.bulk x (X.raw x t) := (X.triangle x t).symm
  rw [l,MulEquiv.symm_apply_apply,MulEquiv.trans_apply]
  have eq : φ (old R (X.raw x t)) = Z.raw x t := k t
  rw [eq]
  exact Z.triangle x t
end Ball

end BK.Geo.Skin
