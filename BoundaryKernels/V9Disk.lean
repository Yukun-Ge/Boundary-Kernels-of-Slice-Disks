import BoundaryKernels.V9Geometry
import BoundaryKernels.SkinMotion

/-! Proposition A for a marked input disk in the closed-ball model.
Only the first disk is supplied. The second disk, the relation, its boundary
map and separation for the formal local replacements are conclusions. -/
noncomputable section
namespace BK.V9
open Geo Geo.Arc Geo.Split Geo.Split.Ends Geo.Skin Geo.Skin.Ball Geo.Round
attribute [local instance] Seed.conn
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3500000

/-- One entry point for Proposition A. The collar data are chosen first.
The remaining inputs are one seed, the marked fold and the meridian.
The quantification over replacements is in Grid.Result. -/
theorem propositionA_disk {O : Set E} (h : Old O) [PathConnectedSpace O] :
    ∃ (r : ℝ) (j : Fusion.Gap (space O) r) (b : Room O r)
      (A : Path (Split.o h j) (Split.far j)),
    let x := anchorOld h j
    let m := peripheral h j b A
    ∀ (X : Seed O) (a : Square.Boundary ≃* Pi1 x)
      (e : Square.T ≃* Pi1 (X.c.initial x)),
      (∀ u, e (Square.old u) = X.raw x (a u)) → e Square.μ = X.raw x m →
    ∃ (n : Pi1 x) (d : Design O) (Z : Seed O),
      e Square.ν = X.raw x n ∧ Realizes h d X.c j b A (shortWord m n) ∧
      RegularDisk O X.locus X.disk ∧ Seed.Construction X Z d ∧
      Nonempty (PairMarking (X.arrow x) (Z.arrow x)) ∧
      (X.arrow x).ker = (Z.arrow x).ker ∧
      defect (X.arrow x) Square.S3 = 0 ∧ defect (Z.arrow x) Square.S3 = 6 ∧
      LeastOrder (Z.arrow x) 6 ∧
      (∀ u v, ¬ StableIso (X.arrow x) (Z.arrow x) u v) ∧
      ¬ X.carries Z ∧ Grid.Result X.edgeMap Z.edgeMap (foot O x) := by
  obtain ⟨r,j,b,A,H⟩ := Ball.realization h
  refine ⟨r,j,b,A,?_⟩
  intro x m X a e fold meridian
  obtain ⟨t,ht⟩ := Square.old_onto Square.ν
  let n := a t
  have hn : e Square.ν = X.raw x n := (congrArg e ht.symm).trans (fold t)
  obtain ⟨φ,hφ⟩ := identify_belt (X.raw x) m n e meridian hn
  obtain ⟨d,hd⟩ := H (shortWord m n)
  obtain ⟨Z,hw,build,reg,pc,α,Φ,_,ident,output⟩ := hd X
  letI := pc
  have left (u : Square.Boundary) :
      X.bulk x (e (Square.old u)) = X.arrow x (α (a u)) := by
    rw [fold]; exact ident (a u)
  have right (u : Square.Boundary) :
      Φ (φ (Square.boundary Square.linear u)) = Z.arrow x (α (a u)) := by
    change Φ (φ (Square.inc Square.linear (Square.old u))) = _
    rw [hφ]
    have eq := output (α (a u))
    rw [← left,MulEquiv.symm_apply_apply] at eq
    exact eq
  let p : PairMarking (X.arrow x) (Z.arrow x) :=
    ⟨a.trans α,e.trans (X.bulk x),φ.trans Φ,left,right⟩
  obtain ⟨same,_,zero,six,least,no⟩ := propositionA p
  refine ⟨n,d,Z,hn,hw,reg,build,⟨p⟩,same,zero,six,least,no,?_,on_exteriors p⟩
  intro moves
  exact no 1 1 (Seed.carries.stableIso X Z x moves 1 1)

end BK.V9
