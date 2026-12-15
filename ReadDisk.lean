import BoundaryKernels
/-! Statement-level client. Expands the target disk and the two boundary arrows.
The isomorphism and the disk are conclusions, and both use the same set. -/
noncomputable section
open Set Monoid.Coprod
namespace BK.Geo.Skin.Ball
open Arc Split Split.Ends Grid Round
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4000000
#print Seed
#print Ready
#print ProperDisk
#print RegularAt
#print NeatAt
#print RegularDisk
#print sphere
#print exterior
#print inclusion
#print Seed.Construction
#print Seed.carries
#check realization
#check tower
#check family
#print Preserves
#check disk_family
#check prescription
#check Example.test

example {O : Set E} (h : Old O) [PathConnectedSpace O] :
    ∃ (r : ℝ) (j : Fusion.Gap (space O) r) (b : Room O r)
      (A : Path (Split.o h j) (Split.far j)),
    ∀ w : Attach.Pre (Pi1 (anchorOld h j)), ∃ m : Design O,
    ∀ X : Seed O,
      let x := anchorOld h j
      let S := removed m.c m.a X.c
      let B := cap (X.raw x) w
      let R := Attach.fresh * B * (inl (X.raw x (peripheral h j b A)))⁻¹ * B⁻¹
      ∃ (d : C(Disc,W)) (i : C(↥(sphere O),↥(exterior S))),
        Topology.IsEmbedding d ∧ range d = turn '' S ∧
        (∀ u : Rim, d (bd u) = X.disk (bd u)) ∧
        (∀ p ∈ turn '' S, Q p < 1 → RegularAt (turn '' S) p) ∧
        (∀ p ∈ turn '' S, Q p = 1 → NeatAt (turn '' S) p) ∧
        (∀ y : sphere O, (i y).val = y.val) ∧
        ∃ Φ : presented R ≃* Pi1 (i (foot O x)),
          ∀ y, Φ (old R ((X.bulk x).symm (X.arrow x y))) = induced i (foot O x) y := by
  obtain ⟨r,j,b,A,V⟩ := realization h
  refine ⟨r,j,b,A,fun w => ?_⟩
  obtain ⟨m,F⟩ := V w
  refine ⟨m,fun X => ?_⟩
  obtain ⟨Z,_,⟨_,e,k,t,_⟩,_,_,_,φ,_,_,g⟩ := F X
  intro x S B R
  have eq : S = Z.c.core := e.symm
  rw [eq]
  exact ⟨Z.disk,Z.edgeMap,k.1.1,k.1.2.1,t,k.2.2.1,k.2.2.2,fun _ => rfl,φ,g⟩

#print axioms realization
#print axioms tower
#print axioms family
#print axioms disk_family
#print axioms prescription
#print axioms Example.test
#eval IO.println "Full sphere inclusion, disk image, boundary, regularity and quotient checked."
end BK.Geo.Skin.Ball

