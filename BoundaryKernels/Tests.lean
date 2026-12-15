import BoundaryKernels.RealCase
import BoundaryKernels.Select

/-! The detection conclusion for the actual two-stage space if the
two chart loops agree with the fixed peripheral markings. Construction
of the space, word and chart is outside the implication. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))

open Function Prescribe Monoid.Coprod
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

variable [PathConnectedSpace O] [PathConnectedSpace Y]
  (A : Path (o h j) (far j)) (g : Pi1 (o h j))

abbrev spelled {C G : Type} [Group G] (w : Word C) (c : C → G) (m : G) :=
  band w (fun a => inl (c a)) (inl m) Attach.fresh

theorem test_word (hi : Surjective (boundaryGroup h j i))
    (w : Word (Co (Pi1 (base i (o h j))))) :
    ∃ c : Co (Pi1 (base i (o h j))) → Pi1 (o h j),
      (∀ b, c b ∈ derivedSeries (Pi1 (o h j)) 1) ∧
      (∀ b, beta h j i (c b) = letters _ b) ∧
      ∃ a γ l r, Drawn h j a A γ l r (spelled w c g) ∧
        Computes h j a i (actual h j a A l r (spelled w c g)) ∧
        (Matches h j a A l r g →
          Same (Prescribe.arrow (boundaryGroup h j i) (beta h j i g) w) (boundaryEnd h j a i)) := by
  obtain ⟨c,hc,he,hr⟩ := boundary_word (surjects h j i hi) g w
  obtain ⟨a,γ,l,r,t,_,_,E⟩ := geometric h j A (spelled w c g) i
  refine ⟨c,hc,he,a,γ,l,r,t,E,fun m => ?_⟩
  have F := fixed_ends h j a A γ l r _ i t m
  change Same ((old (cap (beta h j i) (Attach.raw w c g))).comp (boundaryGroup h j i))
    (boundaryEnd h j a i) at F
  rw [hr] at F
  exact F

variable [Group.FG (Pi1 (i (anchorOld h j)))]

theorem test_family {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (hi : Surjective (boundaryGroup h j i)) (m : Meridian (beta h j i g))
    (ha : Interp.Nonabelian S) {D : Set (Pi1 (base i (o h j)) →* S)} (sel : Selection D)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ w, Outcome (boundaryGroup h j i) (beta h j i g) D k w ∧
      ∃ c : Co (Pi1 (base i (o h j))) → Pi1 (o h j),
      (∀ b, c b ∈ derivedSeries (Pi1 (o h j)) 1) ∧
      (∀ b, beta h j i (c b) = letters _ b) ∧
      ∃ a γ l r, Drawn h j a A γ l r (spelled w c g) ∧
        Computes h j a i (actual h j a A l r (spelled w c g)) ∧
        (Matches h j a A l r g →
          (boundaryEnd h j a i).ker = (boundaryGroup h j i).ker ∧
          (∀ q : Pi1 (base i (o h j)) →* S, Extends (boundaryEnd h j a i)
            (q.comp (boundaryGroup h j i)) ↔ q ∉ D) ∧
          defect (boundaryEnd h j a i) S = Nat.card ↥D ∧
          (D.Nonempty → LeastOrder (boundaryEnd h j a i) (Nat.card S))) := by
  obtain ⟨w,H⟩ := theorem_5_2 ha (boundaryGroup h j i) hi m sel k hk
  obtain ⟨c,hc,he,a,γ,l,r,t,E,M⟩ := test_word h j i A g hi w
  refine ⟨w,H,c,hc,he,a,γ,l,r,t,E,fun e => ?_⟩
  exact ⟨(M e).kernel.trans H.kernel,fun q => ((M e).test _).trans (H.prescribed q),
    ((M e).counts S).trans H.count,fun u => (M e).least (H.least u)⟩

end BK.Geo.Split
