import BoundaryKernels.Paths

/-!
A topological adjunction space and the marked reflection calculation.
No assertion that arbitrary adjunction spaces compute group pushouts is used.
-/
noncomputable section
namespace BK.Geo
namespace Glue
variable {A X Y Z : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (l : C(A,X)) (r : C(A,Y))

inductive Seam : X ⊕ Y → X ⊕ Y → Prop where
  | pair (a : A) : Seam (.inl (l a)) (.inr (r a))

/-- Quotient topology on the disjoint union, identifying the two copies of A. -/
abbrev Space := Quot (Seam l r)

def left : C(X, Space l r) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

def right : C(Y, Space l r) :=
  ⟨fun y => Quot.mk _ (.inr y), continuous_quot_mk.comp continuous_inr⟩

theorem seam_eq : (left l r).comp l = (right l r).comp r :=
  ContinuousMap.ext fun a => Quot.sound (Seam.pair a)

def descend (p : C(X,Z)) (q : C(Y,Z)) (h : ∀ a, p (l a) = q (r a)) :
    C(Space l r,Z) :=
  let ok : ∀ a b, Seam l r a b → Sum.elim p q a = Sum.elim p q b := by
    rintro _ _ ⟨a⟩
    exact h a
  ⟨Quot.lift _ ok, continuous_quot_lift ok
    (continuous_sum_dom.mpr ⟨p.continuous,q.continuous⟩)⟩

/-- Use the fundamental group of the gluing based on the left-hand side.
The change to the seam point on the right is along the equality in the quotient. -/
def toLeft (a : A) : Pi1 (r a) →* Pi1 ((left l r) (l a)) :=
  (along (jump (congrArg (fun f : C(A,Space l r) => f a) (seam_eq l r)))).toMonoidHom.comp
    (induced (right l r) (r a))

theorem match_left (a : A) (v : Pi1 a) :
    toLeft l r a (induced r a v) = induced (left l r) (l a) (induced l a v) := by
  unfold toLeft
  erw [MonoidHom.comp_apply, ← induced_comp, ← induced_comp]
  exact coincide (seam_eq l r) a v

end Glue

namespace Reflect
variable {L R C₀ : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace C₀]
  (a : C(R,C₀)) (b : C(L,R))

/-- C₀ is the old exterior with one forward trace already attached via a.
Attach a second copy of R along its outgoing face, using b on both sides. -/
abbrev Double := Glue.Space (a.comp b) b
abbrev front := Glue.left (a.comp b) b
abbrev back := Glue.right (a.comp b) b

def fold : C(Double a b,C₀) :=
  Glue.descend _ _ (ContinuousMap.id _) a (fun _ => rfl)

theorem split : (fold a b).comp (front a b) = ContinuousMap.id _ := rfl

theorem front_inj (z : C₀) : Function.Injective (induced (front a b) z) :=
  split_inj _ (fold a b) (split a b) z

/-- The two inclusions agree on loops up to change of basepoint. It suffices
that the middle maps onto π₁ of ONE trace. No assumption on π₁ of the double. -/
theorem comparison (y : L) (hb : Function.Surjective (induced b y))
    {x : R} (δ : Path x (b y)) :
    ∃ e : Pi1 ((back a b) x) ≃* Pi1 ((front a b) (a x)), ∀ v : Pi1 x,
      e (induced (back a b) x v) = induced (front a b) (a x) (induced a x v) := by
  let u := (front a b).comp a
  let v := back a b
  have h : u.comp b = v.comp b := Glue.seam_eq _ _
  obtain ⟨d,hd⟩ := square b b u v h y
  have he (t : Pi1 (b y)) : along d (induced v (b y) t) = induced u (b y) t := by
    obtain ⟨s,rfl⟩ := hb t
    exact hd s
  let p := route δ
  refine ⟨((along (travel v p)).symm.trans (along d)).trans (along (travel u p)), ?_⟩
  intro t
  obtain ⟨s,rfl⟩ := (along p).surjective t
  rw [← induced_comp]
  change along (travel u p) (along d ((along (travel v p)).symm
    (induced v x (along p s)))) = induced u x (along p s)
  rw [along_map, MulEquiv.symm_apply_apply, he, along_map]

end Reflect
end BK.Geo

