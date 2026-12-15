import BoundaryKernels.StableMark

/-! The Alexander height tower for the constructed spaces. No
surjectivity of the initial map is needed in this theorem. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))

open Function Prescribe Monoid.Coprod
variable [PathConnectedSpace O] [PathConnectedSpace Y] (g : Pi1 (o h j))

open Aff Height Polynomial Monoid.Coprod
open BK.Rational
attribute [local instance] BK.Rational.pid

def polynomial (a : Pi1 (o h j)) (f : ℤ[X]) :=
  Forward.word f.coeff f.natDegree (f.coeff f.natDegree) (inl g) (inl a) Attach.fresh

theorem ordered (a : Pi1 (o h j)) (f : ℤ[X]) :
    ∃ p, Shows h j p g (polynomial h j g a f) ∧
    Same (BK.Rational.arrow (beta h j i) (beta h j i g) a f) (result h j i p) := by
  obtain ⟨p,hp,H⟩ := realize h j i g (polynomial h j g a f)
  refine ⟨p,hp,?_⟩
  change ∃ e : presented (cap (beta h j i)
    (Forward.raw g f.coeff f.natDegree (f.coeff f.natDegree) a)) ≃* _,
    ∀ t, e (old _ (beta h j i t)) = result h j i p t at H
  rw [ordered_word] at H
  exact H

variable {V' A : Type} [AddCommGroup V'] [Module L V'] [AddCommGroup A] [Module L A]
  {b : Pi1 (o h j) →* Aff L V'} {r : Pi1 (base i (o h j)) →* Aff L A} {J : V' →ₗ[L] A}

theorem tower [Module.Finite L A] (K : Meridian g) (M : Meridian (beta h j i g))
    (hb : Represents g t b) (hr : Represents (beta h j i g) t r)
    (hi : r.comp (beta h j i) = (linear J).comp b) (ht : Module.IsTorsion L A)
    (hne : J ≠ 0) (D : ℤ[X]) (h1 : IsUnit (D.eval 1))
    (hD : ∀ v, specialize t D • J v = 0) :
    ∃ (a : Pi1 (o h j)) (F : ℕ → ℤ[X]) (p : ℕ → Path (o h j).val (o h j).val),
      a ∈ commutator (Pi1 (o h j)) ∧
      (∀ n, Shows h j (p n) g (polynomial h j g a (F n)) ∧
        Same (BK.Rational.arrow (beta h j i) (beta h j i g) a (F n)) (result h j i (p n)) ∧
        (result h j i (p n)).ker = (beta h j i).ker ∧
        Excludes (result h j i (p n)) (result h j i (p n) g)) ∧
      ∀ n k, n ≠ k → ¬ StableIso (result h j i (p n)) (result h j i (p k))
        (result h j i (p n) g) (result h j i (p k) g) := by
  obtain ⟨a,_,N,_,F,ha,_,_,_,_,H,H'⟩ :=
    BK.Rational.theorem_1_1 K M hb hr (i := beta h j i) rfl hi ht hne D h1 hD
  let u (n : ℕ) := N+1+n
  have up (n : ℕ) : N < u n := by unfold u;omega
  choose p hp he using fun n => ordered h j i g a (F (u n))
  refine ⟨a,F ∘ u,p,ha,fun n => ⟨hp n,he n,(he n).kernel.trans (H _ (up n)).2.1,?_⟩,?_⟩
  · intro C T _ _ k hk y hy
    exact (H _ (up n)).2.2 C T k hk y ((he n).pull g hy)
  · intro n k nk eq
    have ne : u n ≠ u k := by unfold u;omega
    exact H' _ _ (up n) (up k) ne ((he n).pair (he k) g g eq)
end BK.Geo.Split
