import BoundaryKernels.Quadratic

/-!
A short, independently compilable client of the library. This example unfolds
the two based equalities and the final word. The path and both halves are
chosen before the cap. No hypothesis is named Matches, Marked or Realized.
The space on the right is the doubled and capped quadratic model.
-/

noncomputable section
open Set Monoid.Coprod
namespace BK.Geo.Split
open Arc Grid Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000

example {O : Set E} (h : Old O) [PathConnectedSpace O] :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d) (A : Path (o h j) (far j)),
    ∀ w : Attach.Pre (Pi1 (anchorOld h j)),
    ∃ (a : Cuff.Box (space O)) (γ : Path (Fusion.start j) (Fusion.stop j))
      (l : Path (Fusion.start j) a.centre) (r : Path (Fusion.stop j) a.centre),
      Tubular.SmoothBox a ∧ OnBand j a γ ∧ Pieces γ l r ∧
      bandClass h j A γ = identify h j (backWord h j w) ∧
      Xend h j a r = fresh h j ∧
      Mend h j a A l = add h j (mu h j A (oldTriangle j b)) ∧
      Timing.NormalForm (Timing.first h) Timing.place true ∧
      Timing.NormalForm (Timing.secondEvent a) a.q false ∧
      ∀ {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y)),
        let f := induced i (anchorOld h j)
        let W := cap f w
        let R := Attach.fresh * W * (inl (f (peripheral h j b A)))⁻¹ * W⁻¹
        ∃ Φ : presented R ≃* Pi1 (Timing.finalArrow h a i (anchorOld h j)),
        ∀ t, Φ (old R (f t)) = induced (Timing.finalArrow h a i) (anchorOld h j) t := by
  obtain ⟨d,j,b,A,H⟩ := product_model h
  refine ⟨d,j,b,A,fun w => ?_⟩
  obtain ⟨a,T⟩ := H w
  have m := (T (ContinuousMap.id O)).1
  obtain ⟨γ,l,r,⟨C,P,D⟩,L,M⟩ := m.1.1.1
  refine ⟨a,γ,l,r,m.1.1.2.1,C,P,D,L,M,m.2.1,m.2.2.1,?_⟩
  intro Y _ _ i f W R
  have e : cap (boundaryGroup h j i) (wordRel (peripheral h j b A) w) = R := by
    unfold R W wordRel
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,cap,fresh_value]
    rfl
  exact rewrite_same e (T i).2

#check product_model
#print axioms product_model
#print axioms both_ends
#print axioms Timing.boundary_eq
#eval IO.println "Expanded model statement checked."

end BK.Geo.Split
