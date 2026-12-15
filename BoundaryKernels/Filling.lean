import BoundaryKernels.Detection
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card

/-! The finite-group part of Lemma 5.3. The entry hypothesis is a
nontrivial finite image of each factorial filling. In particular no
simplicity, perfectness or lower bound on those images is assumed. -/
noncomputable section
namespace BK.Filling
open Prescribe Function Subgroup Interp
variable {G F : Type} [Group G] [Group F]

def SmallImage (r : G) (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : Finite F) (_ : Nontrivial F)
    (q : G →* F), Surjective q ∧ q r = 1 ∧ Nat.card F = n

theorem simple_image (r : G) (h : ∃ n, SmallImage r n) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S)
      (q : G →* S), Surjective q ∧ q r = 1 := by
  classical
  obtain ⟨S,g,f,u,q,hq,eq,c⟩ := Nat.find_spec h
  suffices IsSimpleGroup S from ⟨S,g,f,this,q,hq,eq⟩
  constructor
  intro N hn
  by_cases e : N = ⊤
  · exact Or.inr e
  left
  by_contra ne
  haveI := (nontrivial_iff_ne_bot N).mpr ne
  have hQ : 1 < Nat.card (S ⧸ N) := by
    have z : Nat.card (S ⧸ N) ≠ 1 := by
      rw [← index_eq_card]; exact mt index_eq_one.mp e
    have : 0 < Nat.card (S ⧸ N) := Nat.card_pos
    omega
  haveI := Finite.one_lt_card_iff_nontrivial.mp hQ
  have t : SmallImage r (Nat.card (S ⧸ N)) :=
    ⟨_,inferInstance,inferInstance,inferInstance,(QuotientGroup.mk' N).comp q,
      (QuotientGroup.mk'_surjective N).comp hq,by rw [MonoidHom.comp_apply,eq,map_one],rfl⟩
  have b := Nat.find_min' h t
  rw [← c,card_eq_card_quotient_mul_card_subgroup N] at b
  exact (not_lt_of_le b) (lt_mul_of_one_lt_right (by omega) Finite.one_lt_card)

def FiniteFillings (m l : G) : Prop :=
  ∀ b : ℕ, ∃ n, SmallImage (m*l^b.factorial) n

def Unbounded (G : Type) [Group G] : Prop :=
  ∀ b : ℕ, ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S),
    Nonabelian S ∧ b < Nat.card S ∧ ∃ q : G →* S, Surjective q

theorem no_abelian_image {m l : G} (t : Meridian m) (hl : l ∈ derivedSeries G 1)
    [Nontrivial F] (q : G →* F) (hq : Surjective q) (k : ℕ)
    (eq : q (m*l^k) = 1) : Nonabelian F := by
  intro h
  have hb : derivedSeries F 1 = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr
      (fun y _ => mem_centralizer_iff.mpr (fun x _ => h x y))
  have v := map_derived q hl
  rw [hb,mem_bot] at v
  rw [map_mul,map_pow,v,one_pow,mul_one] at eq
  exact t.survives _ hq eq

theorem unbounded {m l : G} (t : Meridian m) (hl : l ∈ derivedSeries G 1)
    (f : FiniteFillings m l) : Unbounded G := by
  intro b
  obtain ⟨S,g,fs,s,q,hq,eq⟩ := simple_image _ (f b)
  refine ⟨S,g,fs,s,no_abelian_image t hl q hq _ eq,?_,q,hq⟩
  by_contra! le
  have h : q l ^ b.factorial = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((_root_.orderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos le))
  rw [map_mul,map_pow,h,mul_one] at eq
  exact t.survives _ hq eq

/-- A separating finite map on the image of a nontrivial filling
representation suffices, including when that map is not onto. -/
theorem from_rep {R : Type} [Group R] {r : G} (q : G →* R) (h : q r = 1)
    (x : G) (hx : q x ≠ 1)
    (rf : ∀ a : q.range, a ≠ 1 → ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (p : q.range →* F), p a ≠ 1) :
    ∃ n, SmallImage r n := by
  obtain ⟨F,g,f,p,hp⟩ := rf (q.rangeRestrict x) (fun e => hx (congrArg Subtype.val e))
  let a := p.comp q.rangeRestrict
  have n : a.rangeRestrict x ≠ 1 := fun e => hp (congrArg Subtype.val e)
  haveI : Nontrivial a.range := ⟨a.rangeRestrict x,1,n⟩
  refine ⟨_,a.range,inferInstance,inferInstance,inferInstance,a.rangeRestrict,
    a.rangeRestrict_surjective,?_,rfl⟩
  have e : q.rangeRestrict r = 1 := Subtype.ext h
  apply Subtype.ext
  change p (q.rangeRestrict r) = 1
  rw [e,map_one]

end BK.Filling
