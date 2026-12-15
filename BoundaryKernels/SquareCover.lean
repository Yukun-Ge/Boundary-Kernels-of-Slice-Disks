import BoundaryKernels.Marked

/-!
Main entry point for the third pass. Group calculations in the two halves,
the initial colouring and the nonzero kernel are conclusions. The marked
open-set and homotopy data must still be realized on actual exteriors.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
open Cylinder Strip Movie
variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]

def Torus23.firstLoop (t : Torus23 X) : Path t.x t.x :=
  (t.a.turn.map (inc t.U).continuous).trans (t.b.turn.map (inc t.V).continuous).symm

def Torus23.secondLoop (t : Torus23 X) : Path t.x t.x :=
  (t.b.turn.map (inc t.V).continuous).symm.trans (t.a.turn.map (inc t.U).continuous)

def Step.freshLoop {Y : Type} [TopologicalSpace Y] (s : Step Y P) (y : Y)
    (c : Crossing s.U s.V) (δ : Path (s.collar.core y) (lhs s.U s.V c.start)) :
    Path (s.arrow y) (s.arrow y) := wrap (δ.map (inc s.U).continuous) c.circuit

theorem Step.fresh_mark {Y : Type} [TopologicalSpace Y] (s : Step Y P) (y : Y)
    (c : Crossing s.U s.V) (δ : Path (s.collar.core y) (lhs s.U s.V c.start)) :
    loop (s.freshLoop y c δ) = s.fresh y c δ := rfl

/-- Kernel and homeomorphism conclusions after independent local changes.
The agreement of the unmodified kernels uses the SAME based wall.
For changed spaces the common domain is marked by the outside maps. -/
def Result {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(B,Y)) (k : C(B,Z)) (x : B) : Prop :=
  HasKernel (induced i x) ∧ HasKernel (induced k x) ∧ Short.Verdict i k x ∧
  ∀ (J K W : Type) [TopologicalSpace J] [TopologicalSpace K] [TopologicalSpace W]
    (l : C(B,J)) (r : C(B,K)), Replace i l → Replace k r →
    ∀ (S D₀ D₁ : Set W), Pair.Models S D₀ l → Pair.Models S D₁ r →
      (induced r x).ker = (induced l x).ker ∧
        ¬ ∃ f : W ≃ₜ W, Pair.Carries S D₁ D₀ f

theorem result_of_verdict {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace Z] [PathConnectedSpace B] {i : C(B,Y)} {k : C(B,Z)} {x : B}
    (h : HasKernel (induced i x)) (v : Short.Verdict i k x) : Result i k x := by
  refine ⟨h,?_,v,?_⟩
  · obtain ⟨a,ha,hne⟩ := h
    refine ⟨a,?_,hne⟩
    rw [← MonoidHom.mem_ker,v.1]
    exact ha
  · intro J K W _ _ _ l r p q S D₀ D₁ h₀ h₁
    exact local_theorem v p q S D₀ D₁ h₀ h₁

variable {Ω : Set Plane} {a d : Ω} {o : Ω × I}

/-- Markings on the split level are comparisons of actual paths rel endpoints. -/
structure Chart (t : Marked X) (birth : Step (X × I) P)
    (cross : Crossing birth.U birth.V)
    (δ : Path (birth.collar.core (base t.split.x)) (lhs birth.U birth.V cross.start))
    (Ω : Set Plane) (o : Ω × I) (a d : Ω) where
  openSet : IsOpen Ω
  A : Path o (a,(0 : I))
  B : Path o (d,(1 : I))
  dx : Path (a,(0 : I)) (a,(0 : I))
  dm : Path (d,(1 : I)) (d,(1 : I))
  second : Path o o
  map : C(Ω × I,P)
  embedding : Topology.IsEmbedding map
  toChart : Path (birth.arrow (base t.split.x)) (map o)
  newMark : (wrap toChart ((wrap A dx).map map.continuous)).Homotopic
    (birth.freshLoop (base t.split.x) cross δ)
  oldMark : (wrap toChart ((wrap B dm).map map.continuous)).Homotopic
    ((t.split.firstLoop.map (floorMap X).continuous).map birth.arrow.continuous)
  otherMark : (wrap toChart (second.map map.continuous)).Homotopic
    ((t.split.secondLoop.map (floorMap X).continuous).map birth.arrow.continuous)

/-- A conditional theorem about the marked (2,3) case.
The strip is an output, followed by a universal statement about compatible
finishes. This order is essential. No compatible finish is asserted to exist. -/
theorem square_cover (t : Marked X) (birth : Step (X × I) P) (cross : Crossing birth.U birth.V)
    (δ : Path (birth.collar.core (base t.split.x)) (lhs birth.U birth.V cross.start))
    (j : Chart t birth cross δ Ω o a d) :
    ∃ p : Path (a,(0 : I)) (d,(1 : I)), HasStrip p ∧ Function.Injective (j.map ∘ p) ∧
      loop ((j.A.trans p).trans j.B.symm) =
        word (along (route j.B) (loop j.dm)) (loop j.second) (along (route j.A) (loop j.dx)) ∧
      ∀ (R L : Type) [TopologicalSpace R] [TopologicalSpace L] (k : C(wall t.side,R)) (b : C(L,R)),
        Finish (incl t.side) birth.arrow (bottom t.side t.split.x)
          (comparisonPath j.map j.toChart j.A j.dx j.dm p) k b →
        Result (incl t.side) (finish (incl t.side) k b) (bottom t.side t.split.x) := by
  letI := t.paths
  have hx : along (route j.toChart) (induced j.map o (along (route j.A) (loop j.dx))) =
      birth.fresh (base t.split.x) cross δ := Quotient.sound j.newMark
  have hm : along (route j.toChart) (induced j.map o (along (route j.B) (loop j.dm))) =
      induced birth.arrow (base t.split.x) (induced (floorMap X) t.split.x t.split.m) :=
    Quotient.sound j.oldMark
  have hn : along (route j.toChart) (induced j.map o (loop j.second)) =
      induced birth.arrow (base t.split.x) (induced (floorMap X) t.split.x t.split.n) :=
    Quotient.sound j.otherMark
  obtain ⟨p,hp,he,hw,h⟩ := cover_test t.side t.split.x birth cross δ j.openSet j.A j.B
    j.dx j.dm (loop j.second) j.map j.embedding j.toChart t.split.colour hx hm hn
  exact ⟨p,hp,he,hw,fun R L _ _ k b j' => result_of_verdict t.nontrivial (h R L k b j')⟩

end BK.Geo.Grid

