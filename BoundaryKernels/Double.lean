import BoundaryKernels.Handle
import BoundaryKernels.Gluing
import BoundaryKernels.Cylinder

/-!
The conditional theorem for a double of actual topological spaces.
The starting boundary group need not be presented or even finitely generated.
-/
noncomputable section
namespace BK.Geo
open Square

namespace Movie
variable {B Y R L : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace R]
  [TopologicalSpace L] (i : C(B,Y)) (k : C(B,R)) (b : C(L,R))

/-- Cap the forward trace by the starting exterior. -/
abbrev Cap := Glue.Space k i
abbrev first := Glue.left k i
abbrev capMap (x : B) := Glue.toLeft k i x

/-- Attach the reverse along the shared middle face. -/
abbrev Total := Reflect.Double (first i k) b
abbrev finish : C(B, Total i k b) := (Reflect.back (first i k) b).comp k

/-- Nothing about the group or the boundary map of the total space is an input.
The only gluing hypothesis concerns the FIRST gluing. -/
theorem doubled (x : B) (y : L) (δ : Path (k x) (b y))
    (hb : Function.Surjective (induced b y)) {m n : Pi1 x}
    (t : Trace (induced k x) m n)
    (c : Colour (induced i x m) (induced i x n))
    (gl : CanGlue (induced k x) (induced i x) (capMap i k x)) :
    (induced (finish i k b) x).ker = (induced i x).ker ∧
    Blocked (induced (finish i k b) x) S3 := by
  obtain ⟨e,he⟩ := Reflect.comparison (first i k) b y hb δ
  let v := induced (Reflect.back (first i k) b) (k x)
  let u := induced (Reflect.front (first i k) b) (first i k (k x))
  have hu : Function.Injective (e.symm.toMonoidHom.comp u) :=
    e.symm.injective.comp (Reflect.front_inj _ _ _)
  have q : induced (finish i k b) x = v.comp (induced k x) :=
    MonoidHom.ext (induced_comp k (Reflect.back (first i k) b) x)
  rw [q]
  apply consequence t c gl v _ hu
  intro s
  change v (induced k x s) = e.symm (u (Glue.toLeft k i x (induced i x s)))
  rw [Glue.match_left]
  exact (e.eq_symm_apply).mpr (he _)

end Movie

namespace Cylinder
variable {X : Type} [TopologicalSpace X] (S : Set X) (x : X)

def liftLoop : Pi1 x →* Pi1 (bottom S x) := induced (bottom S) x

theorem marked (p : Pi1 x) :
    collapse x (induced (incl S) (bottom S x) (liftLoop S x p)) = p := by
  obtain ⟨γ,rfl⟩ := loop_rep p
  rfl

def liftColour {m n : Pi1 x} (c : Colour m n) :
    Colour (induced (incl S) (bottom S x) (liftLoop S x m))
      (induced (incl S) (bottom S x) (liftLoop S x n)) :=
  c.pull (collapse x).toMonoidHom _ _ (marked S x m) (marked S x n)

end Cylinder

namespace Short
open Cylinder Movie
variable {X P R L : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace R]
  [TopologicalSpace L] (S : Set X) (x : X)
  (u : C(wall S,P)) (v : C(P,R)) (b : C(L,R))

/-- The path and handle assumptions refer only to the intended film pieces. -/
theorem product_double (y : L) (δ : Path (v (u (bottom S x))) (b y))
    (hb : Function.Surjective (induced b y))
    {m n : Pi1 x} (c : Colour m n) {z : Pi1 (u (bottom S x))}
    (hu : Birth (induced u (bottom S x)) z)
    (hv : Saddle (induced v (u (bottom S x))) (relation
      (induced u (bottom S x) (liftLoop S x m)) (induced u (bottom S x) (liftLoop S x n)) z))
    (gl : CanGlue (induced (v.comp u) (bottom S x)) (induced (incl S) (bottom S x))
      (capMap (incl S) (v.comp u) (bottom S x))) :
    (induced (finish (incl S) (v.comp u) b) (bottom S x)).ker =
      (induced (incl S) (bottom S x)).ker ∧
    Blocked (induced (finish (incl S) (v.comp u) b) (bottom S x)) S3 ∧
    ¬ Blocked (induced (incl S) (bottom S x)) S3 := by
  have t : Trace (induced (v.comp u) (bottom S x)) (liftLoop S x m) (liftLoop S x n) := by
    rw [show induced (v.comp u) (bottom S x) =
      (induced v (u (bottom S x))).comp (induced u (bottom S x)) from
      MonoidHom.ext (induced_comp u v _)]
    exact handles hu hv
  obtain ⟨hk,hf⟩ := doubled (incl S) (v.comp u) b _ y δ hb t (liftColour S x c) gl
  exact ⟨hk,hf,onto_unblocked _ (onto S x)⟩

end Short
end BK.Geo

