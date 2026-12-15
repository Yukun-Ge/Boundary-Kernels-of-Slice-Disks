import BoundaryKernels.Collars
import BoundaryKernels.Local

/-!
Replace the two handle assumptions by open covers, collars and
a continuous family of free loops in the old patch. The basepoint
of the attaching circle can slide during the comparison.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V : Set X} {o : X}

/-- The endpoints move together. No fixed basepoint on the annulus is required. -/
def Annular {x y : X} (p : Path x x) (q : Path y y) : Prop :=
  ∃ H : C(I × I,X), (∀ t, H (0,t) = p t) ∧ (∀ t, H (1,t) = q t) ∧
    ∀ s, H (s,0) = H (s,1)

theorem conjugate {x y : X} {p : Path x x} {q : Path y y} (h : Annular p q)
    (τ : Frame o) : ∃ a : Pi1 o,
      label τ p.toContinuousMap * a = a * label τ q.toContinuousMap := by
  obtain ⟨H,h0,h1,hs⟩ := h
  have E : row H 0 = p.toContinuousMap := ContinuousMap.ext h0
  have F : row H 1 = q.toContinuousMap := ContinuousMap.ext h1
  have G : col H 0 = col H 1 := ContinuousMap.ext hs
  refine ⟨label τ (col H 1),?_⟩
  simpa only [E,F,G] using label_flat τ H

theorem replace_rel {A B : Type} [Group A] [Group B] {v : A →* B} {r s t : A}
    (hs : Saddle v s) (ht : r * t = t * s) : Saddle v r := by
  have h : r = t * s * t⁻¹ := eq_mul_inv_iff_mul_eq.mpr ht
  exact ⟨hs.1,by rw [h,conjugate_closure]; exact hs.2⟩

/-- Geometry of the overlap of the two open pieces of a 2-handle.
Its two sheets meet in two feet. The core runs out and back on different sheets. -/
structure Belt (T : Type) [TopologicalSpace T] where
  A : Set T
  B : Set T
  cover : OpenPair A B
  left : SimplyConnectedSpace A
  right : SimplyConnectedSpace B
  arcs : Crossing A B

namespace Belt
variable (s : Belt X)
include s in
theorem connected : PathConnectedSpace X := by
  letI := s.left
  letI := s.right
  exact connected_join s.cover s.arcs.start

theorem generated (t : Pi1 s.arcs.start.val) : ∃ n : ℤ, t = s.arcs.generator ^ n := by
  letI := s.left
  letI := s.right
  exact s.arcs.cyclic s.cover t
end Belt

/-- An old open patch that deforms back onto Y, together with the other
patch. This data works for both forward and reversed handle attachments. -/
structure Step (Y X : Type) [TopologicalSpace Y] [TopologicalSpace X] where
  U : Set X
  V : Set X
  D : OpenPair U V
  old : PathConnectedSpace U
  collar : Collar Y U

namespace Step
variable (s : Step Y X) (y : Y)
abbrev arrow := s.collar.arrow

def fresh (c : Crossing s.U s.V)
    (δ : Path (s.collar.core y) (lhs s.U s.V c.start)) : Pi1 (s.arrow y) :=
  (s.collar.target y c.start δ).symm c.generator

theorem free (c : Crossing s.U s.V)
    (δ : Path (s.collar.core y) (lhs s.U s.V c.start)) :
    Birth (induced s.arrow y) (s.fresh y c δ) := by
  letI := s.old
  exact Change.birth _ _ (s.collar.commute y c.start δ) (c.birth s.D)

/-- Identifying the meridian comparison up to free homotopy, in the
old open set U before killing anything, suffices. -/
def Attached (r : Pi1 y) (belt : Belt (↥(s.U ∩ s.V))) : Prop :=
  ∃ p : Path y y, loop p = r ∧
    Annular (p.map s.collar.core.continuous)
      (belt.arcs.circuit.map (lhs s.U s.V).continuous)

theorem saddle (disk : SimplyConnectedSpace s.V) (belt : Belt (↥(s.U ∩ s.V)))
    (r : Pi1 y) (h : s.Attached y r belt) :
    Saddle (induced s.arrow y) r := by
  letI := s.old
  letI := belt.connected
  let z := belt.arcs.start.val
  let τ := based (s.collar.core y)
  let d := τ (lhs s.U s.V z)
  obtain ⟨δ,hδ⟩ := represented d
  have hs : Saddle (out z) (seam z belt.arcs.generator) :=
    saddle_of_generator s.D z belt.arcs.generator belt.generated
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨t,ht⟩ := conjugate hp τ
  have hl : label τ (p.map s.collar.core.continuous).toContinuousMap =
      induced s.collar.core y (loop p) := label_loop τ (based_at _) _
  have hr : label τ (belt.arcs.circuit.map (lhs s.U s.V).continuous).toContinuousMap =
      along (route δ) (seam z belt.arcs.generator) := by
    rw [label_path,hδ]
    rfl
  rw [hl,hr] at ht
  have e := congrArg (along (route δ)).symm ht
  rw [map_mul,map_mul,MulEquiv.symm_apply_apply] at e
  exact Change.saddle _ _ (s.collar.commute y z δ) (replace_rel hs e)

/-- The reverse direction uses only connectedness of the overlap. -/
theorem onto (disk : SimplyConnectedSpace s.V) (conn : PathConnectedSpace (↥(s.U ∩ s.V))) :
    Function.Surjective (induced s.arrow y) := by
  letI := s.old
  let z := Classical.choice conn.nonempty
  exact s.collar.onto y z (PathConnectedSpace.somePath _ _) s.D
end Step

/-- A finite chain of reversed handles or collars. This property retains
a factorization of a continuous map, with no group hypothesis on that map. -/
inductive Reverse : {A B : Type} → [TopologicalSpace A] → [TopologicalSpace B] → C(A,B) → Prop
  | id (A : Type) [TopologicalSpace A] : Reverse (ContinuousMap.id A)
  | handle {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (s : Step A B)
      (disk : SimplyConnectedSpace s.V) (conn : PathConnectedSpace (↥(s.U ∩ s.V))) : Reverse s.arrow
  | comp {A B C₀ : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C₀]
      (f : C(A,B)) (g : C(B,C₀)) (hf : Reverse f) (hg : Reverse g) : Reverse (g.comp f)

theorem Reverse.onto {b : C(X,Y)} (h : Reverse b) (x : X) :
    Function.Surjective (induced b x) := by
  induction h with
  | id => exact fun a => ⟨a,induced_id a⟩
  | handle s disk conn => exact s.onto _ disk conn
  | comp f g _ _ hf hg =>
    intro t
    obtain ⟨a,rfl⟩ := hg (f x) t
    obtain ⟨u,rfl⟩ := hf x a
    exact ⟨u,induced_comp f g x u⟩

end BK.Geo.Grid

