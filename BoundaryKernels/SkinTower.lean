import BoundaryKernels.SkinMotion

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Split.Ends Grid Prescribe Aff Height Polynomial Monoid.Coprod
open BK.Rational
attribute [local instance] BK.Rational.pid Seed.conn
set_option maxHeartbeats 3500000
variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
    (b : Room O d) (A : Path (Split.o h j) (Split.far j))
    [PathConnectedSpace O] (cap0 : Seed O)
local notation "ξ" => anchorOld h j
local notation "B₀" => Pi1 (anchorOld h j)
local notation "ι" => boundaryGroup h j cap0.c.initial
local notation "μ" => peripheral h j b A
local notation "m₀" => (boundaryGroup h j cap0.c.initial) (peripheral h j b A)
local notation "ν" => (induced (foot O) (anchorOld h j)) (peripheral h j b A)

variable {V T : Type} [AddCommGroup V] [Module L V] [AddCommGroup T] [Module L T]
  {β : Pi1 (anchorOld h j) →* Aff L V} {ρ : Pi1 (cap0.c.initial (anchorOld h j)) →* Aff L T}
  {J : V →ₗ[L] T}

theorem tower [Module.Finite L T] (K : Meridian μ) (M : Meridian m₀)
    (hb : Represents μ t β) (hr : Represents m₀ t ρ)
    (hi : ρ.comp ι = (linear J).comp β) (ht : Module.IsTorsion L T)
    (hne : J ≠ 0) (D : ℤ[X]) (h1 : IsUnit (D.eval 1))
    (hD : ∀ v, specialize t D • J v = 0) :
    ∃ (c : B₀) (p : ℤ[X]) (N l : ℕ) (F : ℕ → ℤ[X]) (a : ℕ → Round.Design O) (Z : ℕ → Seed O),
      c ∈ commutator B₀ ∧ p.eval 1 = 1 ∧ Irreducible (specialize t p) ∧
      Levels J N l ∧ l ≤ N ∧
      (∀ k, N < k → RoundedOrder h j b A cap0.c c (F k) (a k) ∧
        Seed.Construction cap0 (Z k) (a k) ∧ Stage ι m₀ (ι c) t β ρ J p l k (F k) ∧
        ((Z k).arrow ξ).ker = (cap0.arrow ξ).ker ∧
        Excludes ((Z k).arrow ξ) ((Z k).arrow ξ ν)) ∧
      (∀ n k, N < n → N < k → n ≠ k → ¬ StableIso ((Z n).arrow ξ)
        ((Z k).arrow ξ) ((Z n).arrow ξ ν) ((Z k).arrow ξ ν)) ∧
      (∀ n k, N < n → N < k → n ≠ k → ¬ (Z n).carries (Z k)) := by
  obtain ⟨c,p,N,l,F,hc,hp,hq,L,le,H,Y⟩ :=
    BK.Rational.theorem_1_1 K M hb hr (i:=ι) rfl hi ht hne D h1 hD
  choose a P using fun n => rounded_ordered h j b A cap0.c c (F n)
  let s (n : ℕ) := from_word h j b A cap0.good (P n).1
  let Z (n : ℕ) := cap0.produce h j (a n) (s n)
  have sep (n k : ℕ) (hn : N < n) (hk : N < k) (nk : n ≠ k) :
      ¬ StableIso ((Z n).arrow ξ) ((Z k).arrow ξ) ((Z n).arrow ξ ν) ((Z k).arrow ξ ν) := by
    intro e
    have u := ((Z k).pull ξ μ ((Z n).pull ξ μ e).flip).flip
    exact Y _ _ hn hk nk ((P n).2.pair (P k).2 μ μ u)
  refine ⟨c,p,N,l,F,a,Z,hc,hp,hq,L,le,?_,sep,?_⟩
  · intro k hk
    refine ⟨P k,cap0.built h j _ (s k),(H k hk).1,
      (Z k).kernels ξ cap0 ((P k).2.kernel.trans (H k hk).2.1),?_⟩
    intro C U _ _ g hg y hy
    exact (H k hk).2.2 C U g hg y ((P k).2.pull μ ((Z k).pull ξ μ hy))
  exact fun n k hn hk nk e =>
    sep _ _ hn hk nk (Seed.carries.stableIso (Z n) (Z k) ξ e _ _)
end Ball

end BK.Geo.Skin
