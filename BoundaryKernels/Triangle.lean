import BoundaryKernels.Prescription
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! A finite certificate for the target of order sixty. The generator
convention here is the one used in Section 6 of the manuscript. -/
noncomputable section
namespace BK.Square
open Prescribe Function Subgroup

theorem trefoil_generated : closure {μ,ν} = ⊤ := by
  apply (eq_top_iff' _).mpr
  intro x
  induction x using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | Cp i =>
      cases i
      · exact subset_closure (show μ ∈ ({μ,ν} : Set T) from Set.mem_insert _ _)
      · exact subset_closure (show ν ∈ ({μ,ν} : Set T) from Set.mem_insert_of_mem _ rfl)
    | Ci _ h => rw [map_inv]; exact inv_mem h
    | Cm _ _ h t => rw [map_mul]; exact mul_mem h t

theorem trefoil_fg : Group.FG T := by
  classical
  exact ⟨⟨{μ,ν},by simpa using trefoil_generated⟩⟩

def meridian : Meridian μ where
  wind := exp
  unit := exp_m
  generates := by
    have h : μ ∈ normalClosure ({μ} : Set T) := subset_normalClosure rfl
    have k : ν ∈ normalClosure ({μ} : Set T) := by
      rw [conjugate_meridians]
      exact (inferInstance : (normalClosure ({μ} : Set T)).Normal).conj_mem _ h _
    apply top_unique
    rw [← trefoil_generated,closure_le]
    rintro _ (rfl|rfl)
    · exact h
    · exact k

namespace Triangle
abbrev S := ↥(alternatingGroup (Fin 5))
theorem order : Nat.card S = 60 := by
  have h := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm,Fintype.card_fin,show Nat.factorial 5 = 120 from rfl] at h
  rw [Nat.card_eq_fintype_card]
  unfold S
  omega

def a : T := μ*ν*μ
def b : T := μ*ν
theorem square_cube : a^2 = b^3 := by
  rw [a,b,pow_two]
  conv_lhs => rhs; rw [relation]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem first : b⁻¹ * a = μ := by rw [a,b,inv_mul_cancel_left]
theorem second : a * b⁻¹ = ν := by rw [a,b,relation,mul_assoc ν μ ν,mul_inv_cancel_right]

theorem pair_rel {L : Type} [Group L] (A B : L) (h : A^2 = B^3) :
    (B⁻¹*A)*(A*B⁻¹) = B ∧
    (B⁻¹*A)*(A*B⁻¹)*(B⁻¹*A) = (A*B⁻¹)*(B⁻¹*A)*(A*B⁻¹) := by
  have e : (B⁻¹*A)*(A*B⁻¹) = B := by
    rw [← mul_assoc,mul_assoc B⁻¹,← pow_two,h]
    group
  refine ⟨e,?_⟩
  rw [mul_assoc (A*B⁻¹),e]
  group

def toT (A B : S) (h : A^2 = B^3) := rep _ _ (pair_rel A B h).2

theorem ab (A B : S) (h : A^2 = B^3) : toT A B h a = A ∧ toT A B h b = B := by
  have e : toT A B h b = B := by
    rw [b,toT,map_mul,rep_mu,rep_nu]
    exact (pair_rel _ _ h).1
  refine ⟨?_,e⟩
  change toT A B h (b*μ) = A
  rw [map_mul,e,toT,rep_mu,mul_inv_cancel_left]

theorem unique (p q : T →* S) (ha : p a = q a) (hb : p b = q b) : p = q := by
  apply PresentedGroup.ext
  intro t
  cases t
  · change p μ = q μ
    rw [← first,map_mul,map_mul,map_inv,map_inv,ha,hb]
  · change p ν = q ν
    rw [← second,map_mul,map_mul,map_inv,map_inv,ha,hb]

def triangle (A B : S) : Prop :=
  A^2 = 1 ∧ A ≠ 1 ∧ B^3 = 1 ∧ B ≠ 1 ∧ (B⁻¹*A)^5 = 1 ∧ B⁻¹*A ≠ 1

instance (A B : S) : Decidable (triangle A B) := by unfold triangle; infer_instance

def chosen : Set (T →* S) := {q | triangle (q a) (q b)}

theorem generates (q : T →* S) (h : q ∈ chosen) : Surjective q := by
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := h
  let H := q.range
  have t (x : T) : q x ∈ H := ⟨x,rfl⟩
  have u := H.orderOf_dvd_natCard (t a)
  have v := H.orderOf_dvd_natCard (t b)
  have z := H.orderOf_dvd_natCard (H.mul_mem (H.inv_mem (t b)) (t a))
  rw [orderOf_eq_prime ha ha'] at u
  rw [orderOf_eq_prime hb hb'] at v
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [orderOf_eq_prime hc hc'] at z
  have w := H.index_mul_card
  rw [order] at w
  have w' : Nat.card H ≤ 60 := by
    rw [← order]
    exact Nat.card_le_card_of_injective H.subtype H.subtype_injective
  have pos : 0 < Nat.card H := Nat.card_pos
  have cases : Nat.card H = 30 ∨ Nat.card H = 60 := by omega
  apply MonoidHom.range_eq_top.mp
  change H = ⊤
  rcases cases with e|e
  · rw [e] at w
    rcases (normal_of_index_eq_two (H := H) (by omega)).eq_bot_or_eq_top with h|h
    · have hc := card_eq_one.mpr h
      omega
    · exact h
  · exact H.card_eq_iff_eq_top.mp (e.trans order.symm)

theorem selection : Selection chosen := by
  refine ⟨generates,?_⟩
  intro q h e
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := h
  change triangle (e (q a)) (e (q b))
  unfold triangle
  rw [← map_pow e,← map_pow e,← map_inv e,← map_mul e,← map_pow e]
  simp only [e.map_eq_one_iff,ne_eq,ha,hb,hc,ha',hb',hc',not_false_eq_true,and_self]

def param : ↥chosen ≃ {p : S × S // triangle p.1 p.2} where
  toFun q := ⟨(q.val a,q.val b),q.property⟩
  invFun p :=
    let h := p.property.1.trans p.property.2.2.1.symm
    ⟨toT p.val.1 p.val.2 h,by
      change triangle (toT _ _ h a) (toT _ _ h b)
      rw [(ab _ _ h).1,(ab _ _ h).2]
      exact p.property⟩
  left_inv q := by
    have z := ab _ _ (q.property.1.trans q.property.2.2.1.symm)
    exact Subtype.ext (unique _ _ z.1 z.2)
  right_inv p := by
    have z := ab _ _ (p.property.1.trans p.property.2.2.1.symm)
    exact Subtype.ext (Prod.ext z.1 z.2)
end Triangle
end BK.Square
