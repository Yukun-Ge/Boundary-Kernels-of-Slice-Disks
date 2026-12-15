import BoundaryKernels.BoundaryTheorem

/-!
An independent client. The space and its inclusion are written using
the coordinate formula. The existence of an identification between
the two boundary maps is a conclusion of the imported theorem.
-/
noncomputable section
open Set Monoid.Coprod
namespace BK.Geo
open Arc Grid Split Split.Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

#check Round.expanded
#print Round.removed
#print Round.event
#print Round.actual
#print Round.Charts
#print Round.Morse

example {O : Set E} (h : Old O) [PathConnectedSpace O] :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d) (A : Path (o h j) (far j)),
      ∀ w : Attach.Pre (Pi1 (anchorOld h j)), ∃ m : Round.Design O,
        Round.Morse m.c true ∧ Round.Morse m.c false ∧
        ∀ (D : Round.Cap O) [PathConnectedSpace D.openPart],
          let B := Round.removed m.c m.a D
          let f := induced D.initial (anchorOld h j)
          let V := cap f w
          let R := Attach.fresh * V * (inl (f (peripheral h j b A)))⁻¹ * V⁻¹
          ∃ b₀ : C(↥O,↥(Round.outsideSet B)), (∀ x, (b₀ x).val = (x.val,0)) ∧
            (IsCompact D.core → IsCompact B) ∧
            ∃ Φ : presented R ≃* Pi1 (b₀ (anchorOld h j)),
              ∀ t, Φ (old R (f t)) = induced b₀ (anchorOld h j) t := by
  obtain ⟨d,j,b,A,T⟩ := Round.expanded h
  refine ⟨d,j,b,A,fun w => ?_⟩
  obtain ⟨m,_,_,_,c,_,_,_,_,_,U⟩ := T w
  refine ⟨m,c.1,c.2.1,fun D pc => ?_⟩
  obtain ⟨e,k,_,_,p⟩ := U D
  exact ⟨Round.actual m D,e,k,p pc⟩

#print axioms Split.boundary_path
#print axioms Round.morse
#print axioms Round.exact_complement
#print axioms Round.expanded
#eval IO.println "Free boundary, both regular levels, compactness and the quotient checked."

end BK.Geo
