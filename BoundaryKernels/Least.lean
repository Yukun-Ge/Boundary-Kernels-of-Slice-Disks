import BoundaryKernels.Twelve
import BoundaryKernels.Detection
import BoundaryKernels.Exact

/-! Lower bounds without a classification of groups of orders below 24. -/
noncomputable section
namespace BK.Small
open Subgroup Function Square Square.Triangle
variable {F : Type} [Group F] [Finite F]

omit [Finite F] in
theorem small_comm (h : Nat.card F = 2 ∨ Nat.card F = 3 ∨ Nat.card F = 4 ∨ Nat.card F = 9) :
    ∀ x y : F, x*y = y*x := by
  rcases h with h|h|h|h
  · letI := isCyclic_of_prime_card h
    exact IsCyclic.commutative.comm
  · letI := isCyclic_of_prime_card h
    exact IsCyclic.commutative.comm
  · exact IsPGroup.commutative_of_card_eq_prime_sq (p := 2) h
  · exact IsPGroup.commutative_of_card_eq_prime_sq (p := 3) h

theorem meta (h : Nat.card F = 6 ∨ Nat.card F = 12 ∨ Nat.card F = 18) :
    derivedSeries F 2 = ⊥ := by
  have m : ∃ N : Subgroup F, N.Normal ∧
      (Nat.card N = 3 ∨ Nat.card N = 4 ∨ Nat.card N = 9) ∧
      (N.index = 2 ∨ N.index = 3 ∨ N.index = 4) := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 F))
    have u := P.toSubgroup.index_mul_card
    rcases h with h|h|h
    · have ho : Nat.card P = 3 := by
        rw [P.card_eq_multiplicity,h,show (6:ℕ).factorization 3 = 1 from
          valuation (by decide) (by decide) (by decide)]
        decide
      rw [ho] at u
      exact ⟨P.toSubgroup,normal_of_index_eq_two (by omega),Or.inl ho,Or.inl (by omega)⟩
    · obtain ⟨N,hn,d⟩ := either h
      have g := N.index_mul_card
      refine ⟨N,hn,by omega,?_⟩
      rcases d with e|e <;> rw [e] at g <;> omega
    · have ho : Nat.card P = 9 := by
        rw [P.card_eq_multiplicity,h,show (18:ℕ).factorization 3 = 2 from
          valuation (by decide) (by decide) (by decide)]
        decide
      rw [ho] at u
      exact ⟨P.toSubgroup,normal_of_index_eq_two (by omega),Or.inr (Or.inr ho),Or.inl (by omega)⟩
  obtain ⟨N,hn,d,hq⟩ := m
  have v : ∀ a b : F ⧸ N, a*b=b*a := small_comm (by rw [← index_eq_card]; omega)
  have t : derivedSeries F 1 ≤ N := by
    apply commutator_le.mpr
    intro x _ y _
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact v _ _
  have g := small_comm (F := N) (Or.inr d)
  apply le_bot_iff.mp
  apply commutator_le.mpr
  intro a ha b hb
  rw [mem_bot,commutatorElement_eq_one_iff_mul_comm]
  exact congrArg (fun c : N => c.val) (g ⟨a,t ha⟩ ⟨b,t hb⟩)

omit [Finite F] in
theorem root_commutes (x y : F) (n : ℕ) (c : (Nat.card F).Coprime n)
    (h : x*y^n = y^n*x) : x*y = y*x := by
  apply mul_inv_eq_iff_eq_mul.mp
  apply (powCoprime (G := F) c).injective
  change (x*y*x⁻¹)^n = y^n
  rw [conj_pow,h,mul_inv_cancel_right]

omit [Finite F] in
theorem cyclic_pair (q : T →* F) (h : ¬6 ∣ Nat.card F) : q μ = q ν := by
  have u : q a ^ 2 = q b ^ 3 := by rw [← map_pow,← map_pow,square_cube]
  have v : q a * q b = q b * q a := by
    by_cases g : 2 ∣ Nat.card F
    · have c := Nat.prime_three.coprime_iff_not_dvd.mpr
        (show ¬3 ∣ Nat.card F by omega)
      apply root_commutes _ _ 3 c.symm
      rw [← u]; group
    · symm
      apply root_commutes _ _ 2 (Nat.prime_two.coprime_iff_not_dvd.mpr g).symm
      rw [u]; group
  rw [← first,← second,map_mul,map_mul,map_inv]
  exact (Commute.inv_right (show Commute (q a) (q b) from v)).eq.symm

omit [Finite F] in
theorem no_pair (w : Word Bool) (h : ¬6 ∣ Nat.card F) : ¬ Blocked (boundary w) F := by
  rintro ⟨ρ,hρ,no⟩
  rw [same_kernel] at hρ
  obtain ⟨q,rfl⟩ := factor_old old old_onto ρ hρ
  apply no
  rw [restrict_iff]
  refine ⟨q μ,?_⟩
  rw [← cyclic_pair q h,rel_iff,band]
  have neutral (p : Word Bool) : p.eval (letters (q μ) (q μ)) (tr (q μ) (q μ)) = 1 := by
    induction p with
    | coeff i => cases i <;> simp [Word.eval,letters,pair]
    | var k => simp [Word.eval,tr]
    | one => rfl
    | mul _ _ l r => rw [Word.eval,l,r,one_mul]
    | inv _ y => rw [Word.eval,y,inv_one]
  rw [neutral,one_mul,inv_one,mul_one]

theorem least6 : LeastOrder (boundary linear) 6 := by
  refine ⟨⟨S3,inferInstance,inferInstance,?_,blocked3⟩,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; rfl
  · intro L _ _ h
    have h' := Nat.card_pos (α := L)
    exact no_pair _ (by omega)

theorem least24 : LeastOrder (boundary comm) 24 := by
  refine ⟨⟨S4,inferInstance,inferInstance,?_,blocked4⟩,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; rfl
  · intro L _ _ h
    have h' := Nat.card_pos (α := L)
    by_cases d : 6 ∣ Nat.card L
    · exact no_smaller old old_onto (inc comm)
        (Attach.restriction_bijective comm c μ deep_comm in_derived (meta (by omega))).2
    · exact no_pair _ d

/-- Section 7. Counts are numbers of distinct boundary maps. -/
theorem table :
    LeastOrder (boundary linear) 6 ∧ defect (boundary linear) S3 = 6 ∧
    LeastOrder (boundary comm) 24 ∧ defect (boundary comm) S4 = 24 ∧
    ∃ w, Prescribe.Outcome old μ chosen 7 w ∧
      defect ((Prescribe.attach w μ).comp old) S = 120 ∧
      LeastOrder ((Prescribe.attach w μ).comp old) 60 :=
  ⟨least6,defect3,least24,defect4,sixty⟩
end BK.Small
