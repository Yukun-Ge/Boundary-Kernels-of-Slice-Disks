import BoundaryKernels.Quadratic
import BoundaryKernels.Tests

/-! Apply the finite prescription and unbounded family to the actual
capped product models with the original, unslit boundary marking. -/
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
variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y))
open Function Prescribe Monoid.Coprod
local notation "B₀" => Pi1 (anchorOld h j)
local notation "G₀" => Pi1 (i (anchorOld h j))
local notation "ι" => boundaryGroup h j i
local notation "μ" => peripheral h j b A
local notation "m₀" => (boundaryGroup h j i) (peripheral h j b A)

def Chosen (w : Word (Co G₀)) (a : Cuff.Box (space O)) : Prop :=
  (∃ c : Co G₀ → B₀, (∀ t, c t ∈ derivedSeries B₀ 1) ∧ (∀ t, ι (c t) = letters _ t) ∧
    GraphModel h j b A i (spelled w c μ) a) ∧
    Same (Prescribe.arrow ι m₀ w) (graphEnd h j i a)

theorem marked_word (hi : Surjective ι) (w : Word (Co G₀)) :
    ∃ a, Chosen h j b A i w a := by
  obtain ⟨c,hc,he,hr⟩ := boundary_word hi μ w
  obtain ⟨a,H⟩ := quadratic h j b A i (spelled w c μ)
  exact ⟨a,⟨c,hc,he,H⟩,rewrite_same (p:=ι) hr H.2⟩

variable [Group.FG (Pi1 (i (anchorOld h j)))] (hi : Surjective (boundaryGroup h j i))
  (m : Meridian (boundaryGroup h j i (peripheral h j b A))) (k : ℕ) (hk : 2 ≤ k)
include hi m hk

theorem marked_prescription {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (ha : Interp.Nonabelian S) {D : Set (G₀ →* S)} (sel : Selection D) :
    ∃ w a, Outcome ι m₀ D k w ∧ Chosen h j b A i w a ∧
      (graphEnd h j i a).ker = (ι).ker ∧
      (∀ q : G₀ →* S, Extends (graphEnd h j i a) (q.comp ι) ↔ q ∉ D) ∧
      defect (graphEnd h j i a) S = Nat.card ↥D ∧
      (D.Nonempty → LeastOrder (graphEnd h j i a) (Nat.card S)) := by
  obtain ⟨w,H⟩ := theorem_5_2 ha ι hi m sel k hk
  obtain ⟨a,P⟩ := marked_word h j b A i hi w
  exact ⟨w,a,H,P,P.2.kernel.trans H.kernel,fun q => (P.2.test _).trans (H.prescribed q),
    (P.2.counts S).trans H.count,fun e => P.2.least (H.least e)⟩

theorem marked_family (unb : Filling.Unbounded G₀) (bound : ℕ) :
    ∃ (r : ℕ → ℕ) (w : ℕ → Word (Co G₀)) (a : ℕ → Cuff.Box (space O)),
      StrictMono r ∧ (∀ n, bound < r n) ∧
      (∀ n, Chosen h j b A i (w n) (a n) ∧ Member ι m₀ k (r n) (w n) ∧
        (graphEnd h j i (a n)).ker = (ι).ker ∧
        LeastOrder (graphEnd h j i (a n)) (r n)) ∧
      (∀ n l, n ≠ l → ∀ x y, ¬ StableIso (graphEnd h j i (a n))
        (graphEnd h j i (a l)) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Surjective f →
        ∀ x y, ¬ StableIso (graphEnd h j i (a n)) f x y) := by
  obtain ⟨r,w,hr,hb,H,_⟩ := theorem_1_3 ι hi m unb k hk bound
  choose a ha using fun n => marked_word h j b A i hi (w n)
  have L (n : ℕ) := (ha n).2.least (H n).least
  exact ⟨r,w,a,hr,hb,fun n => ⟨ha n,H n,(ha n).2.kernel.trans (H n).kernel,L n⟩,
    fun n l e => (L n).separates (L l) (fun u => e (hr.injective u)),
    fun n _ _ _ _ _ hf => (L n).no_onto hf⟩

end BK.Geo.Split
