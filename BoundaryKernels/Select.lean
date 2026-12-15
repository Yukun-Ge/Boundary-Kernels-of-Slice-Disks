import BoundaryKernels.Marking

/-! Prescription and unbounded detection for the constructed spaces.
The old input is a literal continuous map on the unslit complement. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))

open Function Prescribe Monoid.Coprod
variable [PathConnectedSpace O] [PathConnectedSpace Y] (g : Pi1 (o h j))

omit [PathConnectedSpace Y] in
theorem surjects (hi : Surjective (induced i (forget O (o h j)))) :
    Surjective (beta h j i) := by
  intro a
  obtain ⟨b,rfl⟩ := hi a
  obtain ⟨c,rfl⟩ := (unchanged h (o h j)).2 b
  exact ⟨c,induced_comp _ _ _ _⟩

variable (w : Word (Co (Pi1 (base i (o h j))))) (p : Path (o h j).val (o h j).val)

def Selected : Prop :=
  (∃ c : Co (Pi1 (base i (o h j))) → Pi1 (o h j),
      (∀ a, c a ∈ derivedSeries (Pi1 (o h j)) 1) ∧
      (∀ a, beta h j i (c a) = letters _ a) ∧
      Shows h j p g (band w (fun a => inl (c a)) (inl g) Attach.fresh)) ∧
  Same (Prescribe.arrow (beta h j i) (beta h j i g) w) (result h j i p)

theorem choose_strip (hi : Surjective (beta h j i)) : ∃ p, Selected h j i g w p := by
  obtain ⟨c,hc,he,hr⟩ := boundary_word hi g w
  obtain ⟨p,hp,H⟩ := realize h j i g (band w (fun a => inl (c a)) (inl g) Attach.fresh)
  refine ⟨p,⟨c,hc,he,hp⟩,?_⟩
  change ∃ e : presented (cap (beta h j i) (Attach.raw w c g)) ≃* _,
    ∀ t, e (old _ (beta h j i t)) = result h j i p t at H
  rw [hr] at H
  exact H

variable [Group.FG (Pi1 (base i (o h j)))]
  (hi : Surjective (induced i (forget O (o h j)))) (t : Meridian (beta h j i g))
  (k : ℕ) (hk : 2 ≤ k)
include hi t hk

theorem prescription {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (ha : Interp.Nonabelian S) {D : Set (Pi1 (base i (o h j)) →* S)} (sel : Selection D) :
    ∃ w p, Outcome (beta h j i) (beta h j i g) D k w ∧ Selected h j i g w p ∧
      (result h j i p).ker = (beta h j i).ker ∧
      (∀ q, Extends (result h j i p) (q.comp (beta h j i)) ↔ (q : Pi1 (base i (o h j)) →* S) ∉ D) ∧
      defect (result h j i p) S = Nat.card ↥D ∧
      (D.Nonempty → LeastOrder (result h j i p) (Nat.card S)) := by
  have hi' := surjects h j i hi
  obtain ⟨w,H⟩ := theorem_5_2 ha _ hi' t sel k hk
  obtain ⟨p,U⟩ := choose_strip h j i g w hi'
  exact ⟨w,p,H,U,U.2.kernel.trans H.kernel,fun q => (U.2.test _).trans (H.prescribed q),
    (U.2.counts S).trans H.count,fun e => U.2.least (H.least e)⟩

theorem family (unb : Filling.Unbounded (Pi1 (base i (o h j)))) (b : ℕ) :
    ∃ (r : ℕ → ℕ) (w : ℕ → Word (Co (Pi1 (base i (o h j)))))
      (p : ℕ → Path (o h j).val (o h j).val),
      StrictMono r ∧ (∀ n, b < r n) ∧
      (∀ n, Selected h j i g (w n) (p n) ∧
        Member (beta h j i) (beta h j i g) k (r n) (w n) ∧
        (result h j i (p n)).ker = (beta h j i).ker ∧ LeastOrder (result h j i (p n)) (r n)) ∧
      (∀ n l, n ≠ l → ∀ x y, ¬ StableIso (result h j i (p n)) (result h j i (p l)) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Surjective f →
        ∀ x y, ¬ StableIso (result h j i (p n)) f x y) := by
  have hi' := surjects h j i hi
  obtain ⟨r,w,hr,hb,H,_⟩ := theorem_1_3 _ hi' t unb k hk b
  choose p hp using fun n => choose_strip h j i g (w n) hi'
  have L (n : ℕ) := (hp n).2.least (H n).least
  exact ⟨r,w,p,hr,hb,fun n => ⟨hp n,H n,(hp n).2.kernel.trans (H n).kernel,L n⟩,
    fun n l e => (L n).separates (L l) (fun u => e (hr.injective u)),
    fun n _ _ _ _ _ hf => (L n).no_onto hf⟩
end BK.Geo.Split
