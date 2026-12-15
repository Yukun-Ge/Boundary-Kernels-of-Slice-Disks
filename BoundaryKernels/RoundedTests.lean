import BoundaryKernels.RoundedModel
import BoundaryKernels.MarkedTests

/-! The free boundary of the explicit half-space complement.
All original algebraic hypotheses are retained. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
  (b : Room O d) (A : Path (o h j) (far j))
variable [PathConnectedSpace O]
variable (cap0 : Round.Cap O) [PathConnectedSpace cap0.openPart]
open Function Prescribe Monoid.Coprod
local notation "B₀" => Pi1 (anchorOld h j)
local notation "G₀" => Pi1 (cap0.initial (anchorOld h j))
local notation "ι" => boundaryGroup h j cap0.initial
local notation "μ" => peripheral h j b A
local notation "m₀" => (boundaryGroup h j cap0.initial) (peripheral h j b A)

def RoundedChoice (w : Word (Co G₀)) (a : Round.Design O) : Prop :=
  (∃ c : Co G₀ → B₀, (∀ t, c t ∈ derivedSeries B₀ 1) ∧ (∀ t, ι (c t) = letters _ t) ∧
    Round.Realizes h a cap0 j b A (spelled w c μ)) ∧
    Same (Prescribe.arrow ι m₀ w) (Round.boundary h a cap0 j)

theorem rounded_word (hi : Surjective ι) (w : Word (Co G₀)) :
    ∃ a, RoundedChoice h j b A cap0 w a := by
  obtain ⟨c,hc,he,hr⟩ := boundary_word hi μ w
  obtain ⟨a,H⟩ := Round.rounded_word h j b A (spelled w c μ)
  exact ⟨a,⟨c,hc,he,H cap0⟩,rewrite_same (p:=ι) hr (H cap0).2.2⟩

variable [Group.FG (Pi1 (cap0.initial (anchorOld h j)))] (hi : Surjective (boundaryGroup h j cap0.initial))
  (m : Meridian (boundaryGroup h j cap0.initial (peripheral h j b A))) (k : ℕ) (hk : 2 ≤ k)
include hi m hk

theorem rounded_prescription {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (ha : Interp.Nonabelian S) {D : Set (G₀ →* S)} (sel : Selection D) :
    ∃ w a, Outcome ι m₀ D k w ∧ RoundedChoice h j b A cap0 w a ∧
      (Round.boundary h a cap0 j).ker = (ι).ker ∧
      (∀ q : G₀ →* S, Extends (Round.boundary h a cap0 j) (q.comp ι) ↔ q ∉ D) ∧
      defect (Round.boundary h a cap0 j) S = Nat.card ↥D ∧
      (D.Nonempty → LeastOrder (Round.boundary h a cap0 j) (Nat.card S)) := by
  obtain ⟨w,H⟩ := theorem_5_2 ha ι hi m sel k hk
  obtain ⟨a,P⟩ := rounded_word h j b A cap0 hi w
  exact ⟨w,a,H,P,P.2.kernel.trans H.kernel,fun q => (P.2.test _).trans (H.prescribed q),
    (P.2.counts S).trans H.count,fun e => P.2.least (H.least e)⟩

theorem rounded_family (unb : Filling.Unbounded G₀) (bound : ℕ) :
    ∃ (r : ℕ → ℕ) (w : ℕ → Word (Co G₀)) (a : ℕ → Round.Design O),
      StrictMono r ∧ (∀ n, bound < r n) ∧
      (∀ n, RoundedChoice h j b A cap0 (w n) (a n) ∧ Member ι m₀ k (r n) (w n) ∧
        (Round.boundary h (a n) cap0 j).ker = (ι).ker ∧
        LeastOrder (Round.boundary h (a n) cap0 j) (r n)) ∧
      (∀ n l, n ≠ l → ∀ x y, ¬ StableIso (Round.boundary h (a n) cap0 j)
        (Round.boundary h (a l) cap0 j) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Surjective f →
        ∀ x y, ¬ StableIso (Round.boundary h (a n) cap0 j) f x y) := by
  obtain ⟨r,w,hr,hb,H,_⟩ := theorem_1_3 ι hi m unb k hk bound
  choose a ha using fun n => rounded_word h j b A cap0 hi (w n)
  have L (n : ℕ) := (ha n).2.least (H n).least
  exact ⟨r,w,a,hr,hb,fun n => ⟨ha n,H n,(ha n).2.kernel.trans (H n).kernel,L n⟩,
    fun n l e => (L n).separates (L l) (fun u => e (hr.injective u)),
    fun n _ _ _ _ _ hf => (L n).no_onto hf⟩

end BK.Geo.Split
