import BoundaryKernels.Square
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

/-!
Derived quotients. A word is called deep at d when evaluating it on
commutator-subgroup elements lands in the d-th derived subgroup.
We prove the quotient assertion for every such word, and then discharge
the condition for the explicit word of Proposition 3.3.
-/
namespace BK
open Subgroup
variable {C G H : Type} [Group G] [Group H]

def Deep (d : ℕ) (w : Word C) : Prop :=
  ∀ (K : Type) [Group K] (c : C → K) (z : ℕ → K),
    (∀ i, c i ∈ derivedSeries K 1) → (∀ k, z k ∈ derivedSeries K 1) →
      w.eval c z ∈ derivedSeries K d

lemma map_derived (f : G →* H) {d : ℕ} {g : G} (hg : g ∈ derivedSeries G d) :
    f g ∈ derivedSeries H d :=
  map_derivedSeries_le_derivedSeries f d (mem_map_of_mem f hg)

lemma conj_diff (x y : G) (z : G) (h : x = z * y * z⁻¹) :
    x * y⁻¹ ∈ derivedSeries G 1 := by
  rw [h, ← commutatorElement_def]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

namespace Attach
variable (w : Word C) (c : C → G) (m : G)

lemma agree {p q : Out w c m →* H} (hg : p.comp (j w c m) = q.comp (j w c m))
    (hx : p (x w c m) = q (x w c m)) : p = q := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext hg
  apply FreeGroup.ext_hom
  rintro ⟨⟩
  exact hx

variable {d : ℕ} (hw : Deep d w) (hc : ∀ i, c i ∈ derivedSeries G 1)

include hw hc in
theorem collapse (h : derivedSeries H d = ⊥) (p : Out w c m →* H) :
    p (x w c m) = p (j w c m m) := by
  have he := congrArg p (equation w c m)
  rw [map_rel, map_one, rel_iff] at he
  have hd := conj_diff _ _ _ he
  have hz : ∀ k, tr (p (j w c m m)) (p (x w c m)) k ∈ derivedSeries H 1 :=
    fun _ => (derivedSeries_normal H 1).conj_mem _ hd _
  have hb := hw H (fun i => p (j w c m (c i))) _
    (fun i => map_derived p (map_derived (j w c m) (hc i))) hz
  rw [h, mem_bot] at hb
  unfold band at he
  rw [hb, one_mul, inv_one, mul_one] at he
  exact he

include hw hc in
theorem restriction_bijective (h : derivedSeries H d = ⊥) :
    Function.Bijective (fun p : Out w c m →* H => p.comp (j w c m)) := by
  constructor
  · intro f g hfg
    apply agree w c m hfg
    rw [collapse w c m hw hc h, collapse w c m hw hc h]
    exact DFunLike.congr_fun (show f.comp (j w c m) = g.comp (j w c m) from hfg) m
  · intro q
    apply (extends_iff w c m q).mpr
    refine ⟨q m, ?_⟩
    have hz : ∀ k, tr (q m) (q m) k ∈ derivedSeries H 1 := by
      intro k
      simp only [tr, mul_inv_cancel, mul_one]
      exact one_mem _
    have hb := hw H (fun i => q (c i)) _ (fun i => map_derived q (hc i)) hz
    rw [h, mem_bot] at hb
    rw [rel_iff, band, hb, one_mul, inv_one, mul_one]

end Attach

namespace Derived
attribute [local instance] derivedSeries_normal
variable (d : ℕ)
abbrev DQ (G : Type) [Group G] := G ⧸ derivedSeries G d
def π (G : Type) [Group G] : G →* DQ d G := QuotientGroup.mk' _

lemma onto (G : Type) [Group G] : Function.Surjective (π d G) :=
  QuotientGroup.mk'_surjective _

lemma length (G : Type) [Group G] : derivedSeries (DQ d G) d = ⊥ := by
  rw [← map_derivedSeries_eq (onto d G) d]
  exact QuotientGroup.map_mk'_self _

def induce (f : G →* H) : DQ d G →* DQ d H :=
  QuotientGroup.map _ _ f (fun _ hx => map_derived f hx)

theorem descend (h : derivedSeries H d = ⊥) (p : G →* H) :
    ∃ f : DQ d G →* H, f.comp (π d G) = p := by
  have hk : derivedSeries G d ≤ p.ker := by
    intro x hx
    have hp := map_derived p hx
    rw [h, mem_bot] at hp
    exact hp
  exact ⟨QuotientGroup.lift _ p hk, rfl⟩

/-- A natural bijection on maps to all targets of length ≤ d suffices. -/
theorem criterion (j : G →* H)
    (hb : ∀ (K : Type) [Group K], derivedSeries K d = ⊥ →
       Function.Bijective (fun p : H →* K => p.comp j)) :
    Function.Bijective (induce d j) := by
  obtain ⟨s,hs⟩ := (hb _ (length d G)).2 (π d G)
  obtain ⟨r,hr⟩ := descend d (length d G) s
  have st : r.comp (induce d j) = MonoidHom.id _ := by
    apply (MonoidHom.cancel_right (onto d G)).mp
    change (r.comp (π d H)).comp j = π d G
    rw [hr]
    exact hs
  have ts : (induce d j).comp r = MonoidHom.id _ := by
    apply (MonoidHom.cancel_right (onto d H)).mp
    apply (hb _ (length d H)).1
    change (induce d j).comp ((r.comp (π d H)).comp j) = (π d H).comp j
    rw [hr, show s.comp j = π d G from hs]
    rfl
  exact ⟨Function.LeftInverse.injective (g := r) (fun a => DFunLike.congr_fun st a),
    Function.RightInverse.surjective (g := r) (fun a => DFunLike.congr_fun ts a)⟩

theorem band_bijective (w : Word C) (c : C → G) (m : G)
    (hw : Deep d w) (hc : ∀ i, c i ∈ derivedSeries G 1) :
    Function.Bijective (induce d (Attach.j w c m)) :=
  criterion d _ (fun _ _ h => Attach.restriction_bijective w c m hw hc h)

end Derived
end BK
