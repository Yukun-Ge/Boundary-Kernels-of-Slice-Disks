import BoundaryKernels.Attaching

/-!
The capped criterion with geometric data on the forward and backward
attachments. The saddle comparison is a cylinder of free loops in the
old open patch. No hypothesis mentions the kernel of the saddle map.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
open Cylinder Strip Movie

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  {Ω : Set Plane} {a d : Ω} {o : Ω × I}

def wrap {x y : X} (α : Path x y) (m : Path y y) : Path x x :=
  α.trans (m.trans α.symm)

theorem wrap_loop {x y : X} (α : Path x y) (m : Path y y) :
    loop (wrap α m) = along (route α) (loop m) := rfl

/-- Start at the old base, follow the basing path to the chart, compare
the two positive meridians there and return along the basing path. -/
def comparisonPath {y : P} (chart : C(Ω × I,P)) (ho : Path y (chart o))
    (A : Path o (a,(0 : I))) (dx : Path (a,(0 : I)) (a,(0 : I)))
    (dm : Path (d,(1 : I)) (d,(1 : I))) (p : Path (a,(0 : I)) (d,(1 : I))) : Path y y :=
  wrap ho (((wrap A dx).trans (wrap (A.trans p) dm).symm).map chart.continuous)

theorem comparison_class {y : P} (chart : C(Ω × I,P)) (ho : Path y (chart o))
    (A : Path o (a,(0 : I))) (dx : Path (a,(0 : I)) (a,(0 : I)))
    (dm : Path (d,(1 : I)) (d,(1 : I))) (p : Path (a,(0 : I)) (d,(1 : I))) :
    loop (comparisonPath chart ho A dx dm p) =
      along (route ho) (induced chart o (seamLoop A (loop dx) (loop dm) p)) := rfl

/-- One geometric stage in the capped double after the strip is chosen. -/
structure Finish {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    (i : C(B,Y)) (u : C(Y,P)) (x : B) (γ : Path (u (i x)) (u (i x)))
    {R L : Type} [TopologicalSpace R] [TopologicalSpace L] (k : C(B,R)) (b : C(L,R)) where
  forward : Step P (Cap i k)
  marked : forward.arrow.comp u = Glue.right k i
  disk : SimplyConnectedSpace forward.V
  belt : Belt (↥(forward.U ∩ forward.V))
  annulus : Annular (γ.map forward.collar.core.continuous)
    (belt.arcs.circuit.map (lhs forward.U forward.V).continuous)
  reverse : Reverse b
  middle : L
  toMiddle : Path (k x) (b middle)

/-- The new topological test. All three group hypotheses of the earlier
capped test concerning the handles are deduced from the indicated covers.
The initial colour, the marked chart and the existence of a compatible
finish remain geometric input. -/
theorem cover_test (S : Set X) [PathConnectedSpace (wall S)] (x : X)
    (birth : Step (X × I) P) (cross : Crossing birth.U birth.V)
    (δ : Path (birth.collar.core (base x)) (lhs birth.U birth.V cross.start))
    (hΩ : IsOpen Ω) (A : Path o (a,(0 : I))) (B : Path o (d,(1 : I)))
    (dx : Path (a,(0 : I)) (a,(0 : I))) (dm : Path (d,(1 : I)) (d,(1 : I))) (n' : Pi1 o)
    (chart : C(Ω × I,P)) (hc : Topology.IsEmbedding chart) (ho : Path (birth.arrow (base x)) (chart o))
    {m n : Pi1 x} (c : Colour m n)
    (hx : along (route ho) (induced chart o (along (route A) (loop dx))) =
      birth.fresh (base x) cross δ)
    (hm : along (route ho) (induced chart o (along (route B) (loop dm))) =
      induced birth.arrow (base x) (induced (floorMap X) x m))
    (hn : along (route ho) (induced chart o n') =
      induced birth.arrow (base x) (induced (floorMap X) x n)) :
    ∃ p : Path (a,(0 : I)) (d,(1 : I)), HasStrip p ∧ Function.Injective (chart ∘ p) ∧
      loop ((A.trans p).trans B.symm) =
        word (along (route B) (loop dm)) n' (along (route A) (loop dx)) ∧
      ∀ (R L : Type) [TopologicalSpace R] [TopologicalSpace L]
        (k : C(wall S,R)) (b : C(L,R)),
        Finish (incl S) birth.arrow (bottom S x) (comparisonPath chart ho A dx dm p) k b →
        Short.Verdict (incl S) (finish (incl S) k b) (bottom S x) := by
  obtain ⟨p,hp,he,hw,h⟩ := Short.capped_test S x birth.arrow hΩ A B
    (loop dx) (loop dm) n' chart hc ho c (birth.free (base x) cross δ) hx hm hn
  refine ⟨p,hp,he,hw,?_⟩
  intro R L _ _ k b j
  exact h R L k j.forward.arrow b j.middle j.marked j.toMiddle (j.reverse.onto _)
    (j.forward.saddle _ j.disk j.belt _ ⟨_,comparison_class chart ho A dx dm p,j.annulus⟩)

end BK.Geo.Grid

