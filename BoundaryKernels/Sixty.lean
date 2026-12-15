import BoundaryKernels.Least
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.Nilpotent
import BoundaryKernels.Literal

namespace BK.Small
open Subgroup Equiv MulAction Square Square.Triangle Square.Tree

variable {F : Type} [Group F] [Finite F]

theorem perm_small (α : Type) [Finite α] (h : Nat.card α = 2 ∨
    Nat.card α = 3 ∨ Nat.card α = 4) : IsSolvable (Perm α) := by
  classical
  letI := Fintype.ofFinite α
  rcases h with h|h|h
  · exact isSolvable_of_comm (small_comm (by rw [Nat.card_perm,h];decide))
  · exact ⟨2,meta (by rw [Nat.card_perm,h];decide)⟩
  · haveI : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have v := two_mul_card_alternatingGroup (α := α)
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_perm,h] at v
    haveI : IsSolvable (alternatingGroup α) := ⟨2,meta (by change 2 * Nat.card (alternatingGroup α) = 24 at v;omega)⟩
    apply solvable_of_ker_le_range (alternatingGroup α).subtype Perm.sign
    rw [range_subtype]
    exact le_rfl

theorem fromSylow {p : ℕ} [Fact (Nat.Prime p)] (P : Sylow p F)
    (h : P.toSubgroup.index = 2 ∨ P.toSubgroup.index = 3 ∨ P.toSubgroup.index = 4) :
    IsSolvable F := by
  let H := P.toSubgroup
  haveI : Group.IsNilpotent H := P.isPGroup'.isNilpotent
  haveI : IsSolvable (Perm (F ⧸ H)) := perm_small _ (by rw [←index_eq_card];exact h)
  apply solvable_of_ker_le_range H.subtype (toPermHom F (F ⧸ H))
  rw [range_subtype,←normalCore_eq_ker]
  exact H.normalCore_le

theorem sf (p : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime 6 p) : Squarefree (6*p) := by
  refine squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp hc,?_,
    (Nat.prime_iff.mp hp).squarefree⟩
  exact (squarefree_mul_iff (x := (2:ℕ)) (y := 3)).mpr
    ⟨Nat.coprime_iff_isRelPrime.mp (by decide),
    (Nat.prime_iff.mp Nat.prime_two).squarefree,
    (Nat.prime_iff.mp Nat.prime_three).squarefree⟩

theorem limited (h : Nat.card F < 60) (d : 6 ∣ Nat.card F) : IsSolvable F := by
  have pos := Nat.card_pos (α := F)
  have split : (Nat.card F = 6 ∨ Nat.card F = 12 ∨ Nat.card F = 18) ∨
      (Nat.card F = 30 ∨ Nat.card F = 42) ∨ (Nat.card F = 24 ∨ Nat.card F = 48) ∨
      (Nat.card F = 36 ∨ Nat.card F = 54) := by omega
  rcases split with m|m|m|m
  · exact ⟨2,meta m⟩
  · haveI : IsZGroup F := IsZGroup.of_squarefree (by
      rcases m with e|e <;> rw [e]
      · exact sf 5 (by decide) (by decide)
      · exact sf 7 (by decide) (by decide))
    infer_instance
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 F))
    apply fromSylow P
    have r := P.toSubgroup.index_mul_card
    rw [P.card_eq_multiplicity] at r
    rcases m with e|e
    · rw [e,show (24:ℕ).factorization 2 = 3 from
        valuation (by decide) (by decide) (by decide)] at r
      omega
    · rw [e,show (48:ℕ).factorization 2 = 4 from
        valuation (by decide) (by decide) (by decide)] at r
      omega
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 F))
    apply fromSylow P
    have r := P.toSubgroup.index_mul_card
    rw [P.card_eq_multiplicity] at r
    rcases m with e|e
    · rw [e,show (36:ℕ).factorization 3 = 2 from
        valuation (by decide) (by decide) (by decide)] at r
      omega
    · rw [e,show (54:ℕ).factorization 3 = 3 from
        valuation (by decide) (by decide) (by decide)] at r
      omega


theorem shallow [IsSolvable F] (h : Nat.card F < 60) : derivedSeries F 7 = ⊥ := by
  have aux (n : ℕ) (k : derivedSeries F n ≠ ⊥) :
      2^n * Nat.card (derivedSeries F n) ≤ Nat.card F := by
    induction n with
    | zero => simp only [derivedSeries_zero,card_top,pow_zero,one_mul,le_refl]
    | succ n ih =>
      have hn : derivedSeries F n ≠ ⊥ := by
        intro e
        exact k (by rw [derivedSeries_succ,e,commutator_bot_left])
      have ht : derivedSeries F (n+1) < derivedSeries F n :=
        IsSolvable.commutator_lt_of_ne_bot hn
      have hp : 2 * Nat.card (derivedSeries F (n+1)) ≤ Nat.card (derivedSeries F n) := by
        obtain ⟨j,hj⟩ := Subgroup.card_dvd_of_le ht.le
        have hz := Nat.card_pos (α := derivedSeries F n)
        have hl : 2 ≤ j := by
          by_contra! he
          interval_cases j
          · simp at hj;omega
          · rw [mul_one] at hj
            exact ht.ne (eq_of_le_of_card_ge ht.le hj.le)
        rw [hj,mul_comm 2]
        exact Nat.mul_le_mul_left _ hl
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ hp).trans (ih hn)
  by_contra h'
  have t := aux 7 h'
  have u := Nat.card_pos (α := derivedSeries F 7)
  omega

theorem literal_sixty :
    LeastOrder (boundary explicit) 60 ∧ defect (boundary explicit) S = 120 := by
  refine ⟨⟨⟨S,inferInstance,inferInstance,Triangle.order,explicit_result.1⟩,?_⟩,literal_count⟩
  intro L _ _ h
  by_cases d : 6 ∣ Nat.card L
  · haveI : IsSolvable L := limited h d
    exact no_smaller old old_onto (inc explicit)
      (Attach.restriction_bijective explicit c μ all_leaves.deep in_derived (shallow h)).2
  · exact no_pair _ d

end BK.Small
