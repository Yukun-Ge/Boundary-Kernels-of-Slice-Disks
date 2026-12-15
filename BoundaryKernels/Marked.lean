import BoundaryKernels.Wall

/-!
Detect an element of the actual wall group that is trivial in the product.
It is enough to separate two representations on the arc exterior that
agree on the outer annulus. No presentation of the wall group is assumed.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
open Cylinder

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group F]

theorem onto_along (f : C(X,Y)) {x y : X} (d : Path x y)
    (h : Function.Surjective (induced f y)) : Function.Surjective (induced f x) := by
  intro a
  obtain ⟨b,hb⟩ := h ((along (travel f (route d))).symm a)
  refine ⟨along (route d) b,?_⟩
  rw [along_map,hb,MulEquiv.apply_symm_apply]

theorem onto_section [PathConnectedSpace X] (f : C(X,Y)) (g : C(Y,X))
    (h : f.comp g = ContinuousMap.id Y) (x : X) : Function.Surjective (induced f x) := by
  apply onto_along f (PathConnectedSpace.somePath x (g (f x)))
  have e : Function.Surjective (induced (f.comp g) (f x)) := by
    rw [h]
    exact fun a => ⟨a,induced_id a⟩
  intro a
  obtain ⟨b,hb⟩ := e a
  exact ⟨induced g (f x) b,(induced_comp _ _ _ _).symm.trans hb⟩

def HasKernel {A C : Type} [Group A] [Group C] (f : A →* C) : Prop :=
  ∃ t, f t = 1 ∧ t ≠ 1

theorem kernel_along (f : C(X,Y)) {x y : X} (d : Path x y) (h : HasKernel (induced f y)) :
    HasKernel (induced f x) := by
  obtain ⟨t,ht,hne⟩ := h
  refine ⟨along (route d) t,?_,?_⟩
  · rw [along_map,ht,map_one]
  · intro e
    exact hne ((along (route d)).injective (e.trans (map_one _).symm))

namespace Wall
variable (S : Set X) [PathConnectedSpace X] [PathConnectedSpace S]

/-- At the seam the two projections to X agree through the outer side S.
Their common map from the wall to X is therefore not injective on loops
whenever the specified representations differ. -/
theorem difference (s : S) (f g : Pi1 s.val →* F)
    (h : ∀ t, f (induced (inc S) s t) = g (induced (inc S) s t))
    (d : Pi1 s.val) (hne : f d ≠ g d) :
    HasKernel (induced (project S) (mid S s).val) := by
  letI := low_connected S
  letI := high_connected S
  letI := middle_connected S
  let z := mid S s
  let l := induced (πlow S) (lhs (low S) (high S) z)
  let r := induced (πhigh S) (rhs (low S) (high S) z)
  have eq (a : Pi1 z) : (f.comp l) (seam z a) = (g.comp r) (rightSeam z a) := by
    obtain ⟨p,rfl⟩ := loop_rep a
    exact h (induced (midProject S) z (loop p))
  obtain ⟨q,hq,hq'⟩ := gluing (patches S) z (f.comp l) (g.comp r) eq
  obtain ⟨a,ha⟩ := onto_section (πlow S) (down S) rfl (lhs (low S) (high S) z) d
  obtain ⟨b,hb⟩ := onto_section (πhigh S) (up S) rfl (rhs (low S) (high S) z) d
  have hl : induced (project S) z.val (out z a) = d :=
    (induced_comp (inc (low S)) (project S) _ a).symm.trans ha
  have hr : induced (project S) z.val (other z b) = d :=
    (induced_comp (inc (high S)) (project S) _ b).symm.trans hb
  let A : Pi1 z.val := out z a
  let B : Pi1 z.val := other z b
  change induced (project S) z.val A = d at hl
  change induced (project S) z.val B = d at hr
  refine ⟨A * B⁻¹,?_,?_⟩
  · change induced (project S) z.val _ = 1
    rw [map_mul,map_inv,hl,hr,mul_inv_cancel]
  · intro e
    have t := congrArg q (mul_inv_eq_one.mp e)
    have he : f (l a) = g (r b) :=
      (DFunLike.congr_fun hq a).symm.trans (t.trans (DFunLike.congr_fun hq' b))
    exact hne ((congrArg f ha).symm.trans (he.trans (congrArg g hb)))

theorem old_kernel (s : S) (f g : Pi1 s.val →* F)
    (h : ∀ t, f (induced (inc S) s t) = g (induced (inc S) s t))
    (d : Pi1 s.val) (hne : f d ≠ g d) (x : X) :
    HasKernel (induced (incl S) (bottom S x)) := by
  letI := wall_connected S
  obtain ⟨a,ha,he⟩ := kernel_along (project S) (PathConnectedSpace.somePath (bottom S x) _)
    (difference S s f g h d hne)
  refine ⟨a,?_,he⟩
  apply (collapse x).injective
  rw [map_one]
  rw [project,induced_comp] at ha
  exact ha

end Wall

/-- A marked (2,3) torus split, with a specified side annulus.
The positive meridian comparison is a homotopy of paths. -/
structure Marked (X : Type) [TopologicalSpace X] where
  split : Torus23 X
  side : Set X
  annulus : Belt side
  stem : Path split.x annulus.arcs.start.val.val
  positive : (wrap stem (annulus.arcs.circuit.map (inc side).continuous)).Homotopic
    ((split.a.turn.map (inc split.U).continuous).trans (split.b.turn.map (inc split.V).continuous).symm)

namespace Marked
open Square
variable (m : Marked X)

theorem paths : PathConnectedSpace (wall m.side) := by
  letI := m.annulus.connected
  letI := m.split.a.belt.connected
  letI := m.split.b.belt.connected
  letI := connected_join m.split.cover m.split.z
  exact Wall.wall_connected _

theorem nontrivial : HasKernel (induced (incl m.side) (bottom m.side m.split.x)) := by
  letI := m.annulus.connected
  letI := m.split.a.belt.connected
  letI := m.split.b.belt.connected
  letI := connected_join m.split.cover m.split.z
  let u := m.split.colour.paint
  let v := (mer M3).comp m.split.colour.wind
  let e := along (route m.stem)
  have hm : e (induced (inc m.side) m.annulus.arcs.start.val m.annulus.arcs.generator) =
      m.split.m := Quotient.sound m.positive
  have he : u m.split.m = v m.split.m := by
    rw [show u m.split.m = M3 from m.split.colour.blue]
    change M3 = M3 ^ (m.split.colour.wind m.split.m).toAdd
    rw [m.split.colour.first]
    exact (zpow_one _).symm
  refine Wall.old_kernel m.side m.annulus.arcs.start.val (u.comp e.toMonoidHom)
    (v.comp e.toMonoidHom) ?_ (e.symm m.split.n) ?_ m.split.x
  · intro a
    obtain ⟨k,rfl⟩ := m.annulus.generated a
    change u (e (induced (inc m.side) m.annulus.arcs.start.val (m.annulus.arcs.generator ^ k))) =
      v (e (induced (inc m.side) m.annulus.arcs.start.val (m.annulus.arcs.generator ^ k)))
    simp only [map_zpow,hm,he]
  · change u (e (e.symm m.split.n)) ≠ v (e (e.symm m.split.n))
    rw [e.apply_symm_apply,show u m.split.n = N3 from m.split.colour.red]
    change N3 ≠ M3 ^ (m.split.colour.wind m.split.n).toAdd
    rw [m.split.colour.second]
    exact (show N3 ≠ M3 ^ (1 : ℤ) by decide +kernel)

end Marked
end BK.Geo.Grid

