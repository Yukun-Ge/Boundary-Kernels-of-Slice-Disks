import BoundaryKernels.Presentation

/-!
The algebraic pushouts used in Lemmas 2.1 and 3.1. The group construction
does not assume that the attaching homomorphisms are injective.
-/
namespace BK.Push
open Monoid.Coprod
variable {A G H D : Type} [Group A] [Group G] [Group H] [Group D]
variable (l : A →* G) (r : A →* H)

def normal : Subgroup (Monoid.Coprod G H) :=
  Subgroup.normalClosure (Set.range (fun a => inl (l a) * (inr (r a))⁻¹))

instance : (normal l r).Normal := by unfold normal; infer_instance

abbrev Amalg := Monoid.Coprod G H ⧸ normal l r
def left : G →* Amalg l r := (QuotientGroup.mk' _).comp inl
def right : H →* Amalg l r := (QuotientGroup.mk' _).comp inr

lemma glue (a : A) : left l r (l a) = right l r (r a) := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk' (normal l r) (inl (l a) * (inr (r a))⁻¹) = 1
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure (Set.mem_range_self a)

def descend (f : G →* D) (g : H →* D) (h : ∀ a, f (l a) = g (r a)) :
    Amalg l r →* D :=
  QuotientGroup.lift (normal l r) (lift f g) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, rfl⟩
    change lift f g (inl (l a) * (inr (r a))⁻¹) = 1
    rw [map_mul, map_inv, lift_apply_inl, lift_apply_inr, mul_inv_eq_one]
    exact h a)

@[simp] theorem desc_left (f : G →* D) (g : H →* D) (h : ∀ a, f (l a) = g (r a)) :
    (descend l r f g h).comp (left l r) = f := rfl

@[simp] theorem desc_right (f : G →* D) (g : H →* D) (h : ∀ a, f (l a) = g (r a)) :
    (descend l r f g h).comp (right l r) = g := rfl

theorem unique {f g : Amalg l r →* D} (h₁ : f.comp (left l r) = g.comp (left l r))
    (h₂ : f.comp (right l r) = g.comp (right l r)) : f = g := by
  apply QuotientGroup.monoidHom_ext
  exact Monoid.Coprod.hom_ext h₁ h₂

def fold : Amalg l l →* G :=
  descend l l (MonoidHom.id G) (MonoidHom.id G) (fun _ => rfl)

lemma fold_onto : Function.Surjective (fold l) := fun g => ⟨left l l g, rfl⟩

/-- Under the literal gluing and the surjectivity of the incoming map at
the middle level, both ends give the very same injection. -/
lemma ends_agree (h : Function.Surjective l) : left l l = right l l := by
  ext x
  obtain ⟨a, rfl⟩ := h x
  exact glue l l a

/-- Group-theoretic part of the time-reverse gluing. -/
def doubleEquiv (h : Function.Surjective l) : Amalg l l ≃* G where
  toFun := fold l
  invFun := left l l
  left_inv := by
    have hf : (left l l).comp (fold l) = MonoidHom.id _ := by
      apply unique
      · rfl
      · exact ends_agree l h
    intro x
    exact DFunLike.congr_fun hf x
  right_inv _ := rfl
  map_mul' := map_mul (fold l)

end BK.Push

namespace BK
variable {G S : Type} [Group G] [Group S]

/-- The homomorphism from the infinite cyclic meridian group. -/
def mer (m : G) : Multiplicative ℤ →* G where
  toFun k := m ^ k.toAdd
  map_one' := zpow_zero m
  map_mul' a b := zpow_add m a.toAdd b.toAdd

/-- Group data from a local knot. A split infinite cyclic meridian suffices. -/
structure Sphere (S : Type) [Group S] where
  m : S
  exp : S →* Multiplicative ℤ
  unit : exp m = Multiplicative.ofAdd (1:ℤ)

namespace Sphere
variable (s : Sphere S) (m : G)

abbrev SumGroup := Push.Amalg (mer m) (mer s.m)

def includeOld : G →* s.SumGroup m := Push.left _ _

lemma mer_section (k : Multiplicative ℤ) : s.exp (mer s.m k) = k := by
  change s.exp (s.m ^ k.toAdd) = k
  rw [map_zpow, s.unit]
  apply Multiplicative.toAdd.injective
  simp

def retract : s.SumGroup m →* G :=
  Push.descend _ _ (MonoidHom.id _) ((mer m).comp s.exp)
    (fun a => by rw [MonoidHom.comp_apply, mer_section, MonoidHom.id_apply])

theorem split : (s.retract m).comp (s.includeOld m) = MonoidHom.id _ := rfl

end Sphere
end BK
