import BoundaryKernels.Triangle
import Mathlib.GroupTheory.Sylow

/-! Only orders divisible by six can support a noncommuting braid pair.
Below 24 the only cases needed are 6, 12, 18. -/
noncomputable section
namespace BK.Small
open Subgroup Function
variable {G : Type} [Group G] [Finite G]

theorem valuation {p n k : ℕ} [hp : Fact (Nat.Prime p)] (hn : n ≠ 0)
    (h : p^k ∣ n) (t : ¬p^(k+1) ∣ n) : n.factorization p = k := by
  rw [hp.out.pow_dvd_iff_le_factorization hn] at h t
  omega

theorem either (h : Nat.card G = 12) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 4) := by
  classical
  have u3 : (12:ℕ).factorization 3 = 1 := valuation (by decide) (by decide) (by decide)
  have u2 : (12:ℕ).factorization 2 = 2 := valuation (by decide) (by decide) (by decide)
  have ord (P : Sylow 3 G) : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity,h,u3]; decide
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have u := P.toSubgroup.index_mul_card
  rw [ord P,h] at u
  have k := P.card_dvd_index
  rw [show P.toSubgroup.index = 4 by omega] at k
  have r := card_sylow_modEq_one 3 G
  change Nat.card (Sylow 3 G) % 3 = 1 at r
  have a := Nat.le_of_dvd (by decide : 0 < 4) k
  by_cases e : Nat.card (Sylow 3 G) = 1
  · rw [P.card_eq_index_normalizer,index_eq_one,normalizer_eq_top_iff] at e
    exact ⟨P.toSubgroup,e,Or.inl (ord P)⟩
  have z : Nat.card (Sylow 3 G) = 4 := by omega
  let T := {x : G | orderOf x = 3}
  have choose (Q : Sylow 3 G) : ∃ x : G, x ∈ Q.toSubgroup ∧ x ≠ 1 := by
    haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [ord Q]; decide)
    obtain ⟨x,hx⟩ := exists_ne (1 : Q)
    exact ⟨x.val,x.property,fun t => hx (Subtype.ext t)⟩
  choose g hg hne using choose
  have of_mem (Q : Sylow 3 G) (x : G) (hx : x ∈ Q.toSubgroup) (ne : x ≠ 1) :
      orderOf x = 3 := by
    have d := Q.toSubgroup.orderOf_dvd_natCard hx
    rw [ord Q,Nat.dvd_prime Nat.prime_three] at d
    exact d.resolve_left (mt orderOf_eq_one_iff.mp ne)
  let f (Q : Sylow 3 G) (j : Bool) := if j then g Q else (g Q)⁻¹
  have fm (Q : Sylow 3 G) (j : Bool) : f Q j ∈ Q.toSubgroup := by
    cases j
    · exact inv_mem (hg Q)
    · exact hg Q
  have ft (Q : Sylow 3 G) (j : Bool) : orderOf (f Q j) = 3 := by
    apply of_mem Q _ (fm Q j)
    cases j <;> simp [f,hne]
  have gen (Q : Sylow 3 G) (j : Bool) : zpowers (f Q j) = Q.toSubgroup :=
    eq_of_le_of_card_ge (zpowers_le.mpr (fm Q j))
      (by rw [ord Q,Nat.card_zpowers,ft])
  have distinct (Q : Sylow 3 G) : g Q ≠ (g Q)⁻¹ := by
    intro hu
    have hv : g Q ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hu
    have hx := orderOf_dvd_iff_pow_eq_one.mpr hv
    rw [of_mem Q _ (hg Q) (hne Q)] at hx
    revert hx; decide
  let inc : Sylow 3 G × Bool → ↥T := fun p => ⟨f p.1 p.2,ft p.1 p.2⟩
  have inj : Injective inc := by
    rintro ⟨Q,j⟩ ⟨R,l⟩ hd
    have hf : f Q j = f R l := congrArg Subtype.val hd
    have er : Q = R := Sylow.ext (by rw [← gen Q j,← gen R l,hf])
    subst R
    cases j <;> cases l <;> first | rfl | exact False.elim (distinct Q hf) |
      exact False.elim (distinct Q hf.symm)
  have card := Nat.card_le_card_of_injective inc inj
  rw [Nat.card_prod,z,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at card
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have o : Nat.card Q = 4 := by rw [Q.card_eq_multiplicity,h,u2]; decide
  letI := Fintype.ofFinite G
  have out : Nat.card ↥Tᶜ ≤ 4 := by
    change Nat.card {x : G // ¬ orderOf x = 3} ≤ 4
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card,h]
    change 12 - Nat.card ↥T ≤ 4
    omega
  have outQ (R : Sylow 2 G) : R.toSubgroup.carrier ⊆ Tᶜ := by
    intro x hx hx'
    have hd := R.toSubgroup.orderOf_dvd_natCard hx
    rw [show orderOf x = 3 from hx',R.card_eq_multiplicity,h,u2] at hd
    revert hd; decide +kernel
  have allQ (R : Sylow 2 G) : R = Q := by
    have oo : Nat.card R = 4 := by rw [R.card_eq_multiplicity,h,u2]; decide
    let j : Q → ↥Tᶜ := fun p => ⟨p.val,outQ Q p.property⟩
    have ij : Injective j := fun _ _ e => Subtype.ext (congrArg (fun x : ↥Tᶜ => x.val) e)
    have sj := ((Nat.bijective_iff_injective_and_card j).mpr
      ⟨ij,le_antisymm (Nat.card_le_card_of_injective j ij) (o.symm ▸ out)⟩).2
    apply Sylow.ext
    apply eq_of_le_of_card_ge _ (by rw [o,oo])
    intro x hx
    obtain ⟨a,ea⟩ := sj ⟨x,outQ R hx⟩
    exact (show a.val = x from congrArg Subtype.val ea) ▸ a.property
  refine ⟨Q.toSubgroup,normalizer_eq_top_iff.mp ?_,Or.inr o⟩
  exact (eq_top_iff' _).mpr fun x => Sylow.smul_eq_iff_mem_normalizer.mp (allQ (x • Q))

end BK.Small
