import BoundaryKernels.Quadratic
import BoundaryKernels.Stages

/-! The height construction on the genuine unslit boundary maps of
the product models. Retain the actual levels and all large indices. -/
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
open Prescribe Aff Height Polynomial Monoid.Coprod
open BK.Rational
attribute [local instance] BK.Rational.pid
local notation "B₀" => Pi1 (anchorOld h j)
local notation "G₀" => Pi1 (i (anchorOld h j))
local notation "ι" => boundaryGroup h j i
local notation "μ" => peripheral h j b A
local notation "m₀" => (boundaryGroup h j i) (peripheral h j b A)

def orderedBand (c : B₀) (f : ℤ[X]) :=
  Forward.word f.coeff f.natDegree (f.coeff f.natDegree) (inl μ) (inl c) Attach.fresh

def OrderedModel (c : B₀) (f : ℤ[X]) (a : Cuff.Box (space O)) : Prop :=
  GraphModel h j b A i (orderedBand h j b A c f) a ∧
  Same (BK.Rational.arrow ι m₀ c f) (graphEnd h j i a)

theorem marked_ordered (c : B₀) (f : ℤ[X]) : ∃ a, OrderedModel h j b A i c f a := by
  obtain ⟨a,H⟩ := quadratic h j b A i (orderedBand h j b A c f)
  exact ⟨a,H,rewrite_same (p:=ι) (ordered_word ι μ c f.coeff f.natDegree
    (f.coeff f.natDegree)) H.2⟩

variable {V T : Type} [AddCommGroup V] [Module L V] [AddCommGroup T] [Module L T]
  {β : Pi1 (anchorOld h j) →* Aff L V} {ρ : Pi1 (i (anchorOld h j)) →* Aff L T}
  {J : V →ₗ[L] T}

theorem marked_tower [Module.Finite L T] (K : Meridian μ) (M : Meridian m₀)
    (hb : Represents μ t β) (hr : Represents m₀ t ρ)
    (hi : ρ.comp ι = (linear J).comp β) (ht : Module.IsTorsion L T)
    (hne : J ≠ 0) (D : ℤ[X]) (h1 : IsUnit (D.eval 1))
    (hD : ∀ v, specialize t D • J v = 0) :
    ∃ (c : B₀) (p : ℤ[X]) (N l : ℕ) (F : ℕ → ℤ[X]) (a : ℕ → Cuff.Box (space O)),
      c ∈ commutator B₀ ∧ p.eval 1 = 1 ∧ Irreducible (specialize t p) ∧
      Levels J N l ∧ l ≤ N ∧
      (∀ k, N < k → OrderedModel h j b A i c (F k) (a k) ∧
        Stage ι m₀ (ι c) t β ρ J p l k (F k) ∧
        (graphEnd h j i (a k)).ker = (ι).ker ∧
        Excludes (graphEnd h j i (a k)) (graphEnd h j i (a k) μ)) ∧
      (∀ n k, N < n → N < k → n ≠ k → ¬ StableIso (graphEnd h j i (a n))
        (graphEnd h j i (a k)) (graphEnd h j i (a n) μ) (graphEnd h j i (a k) μ)) := by
  obtain ⟨c,p,N,l,F,hc,hp,hq,L,le,H,Y⟩ :=
    BK.Rational.theorem_1_1 K M hb hr (i:=ι) rfl hi ht hne D h1 hD
  choose a P using fun n => marked_ordered h j b A i c (F n)
  refine ⟨c,p,N,l,F,a,hc,hp,hq,L,le,?_,?_⟩
  · intro k hk
    refine ⟨P k,(H k hk).1,(P k).2.kernel.trans (H k hk).2.1,?_⟩
    intro C U _ _ g hg y hy
    exact (H k hk).2.2 C U g hg y ((P k).2.pull μ hy)
  · intro n k hn hk nk eq
    exact Y _ _ hn hk nk ((P n).2.pair (P k).2 μ μ eq)

end BK.Geo.Split
