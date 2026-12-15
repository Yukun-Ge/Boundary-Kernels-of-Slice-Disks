import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Coprod.Basic

/-!
Equation (1) of "Distinguishing slice disks with the same boundary kernel".
We take the presentation as the algebraic input. Nothing here identifies it
with the fundamental group of a geometric exterior.
-/
namespace BK

/-- A finite word in old coefficients and positive translates.
The variable with index k represents z_(k+1), never z_0. -/
inductive Word (C : Type) where
  | coeff : C → Word C
  | var : ℕ → Word C
  | one : Word C
  | mul : Word C → Word C → Word C
  | inv : Word C → Word C

variable {C G H : Type} [Group G] [Group H]

def Word.eval (c : C → G) (z : ℕ → G) : Word C → G
  | .coeff i => c i
  | .var k => z k
  | .one => 1
  | .mul a b => a.eval c z * b.eval c z
  | .inv a => (a.eval c z)⁻¹

@[simp] theorem Word.map_eval (f : G →* H) (c : C → G) (z : ℕ → G) (w : Word C) :
    f (w.eval c z) = w.eval (fun i => f (c i)) (fun k => f (z k)) := by
  induction w <;> simp_all only [Word.eval, map_one, map_mul, map_inv]

/-- The translate indexed by k is μ^(k+1) (x μ⁻¹) μ^(-(k+1)). -/
def tr (m x : G) (k : ℕ) : G :=
  m ^ (k+1) * (x * m⁻¹) * (m ^ (k+1))⁻¹

def band (w : Word C) (c : C → G) (m x : G) : G := w.eval c (tr m x)

def rel (w : Word C) (c : C → G) (m x : G) : G :=
  x * band w c m x * m⁻¹ * (band w c m x)⁻¹

theorem rel_iff (w : Word C) (c : C → G) (m x : G) :
    rel w c m x = 1 ↔ x = band w c m x * m * (band w c m x)⁻¹ := by
  unfold rel
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]

@[simp] theorem map_rel (f : G →* H) (w : Word C) (c : C → G) (m x : G) :
    f (rel w c m x) = rel w (fun i => f (c i)) (f m) (f x) := by
  simp only [rel, band, tr, map_mul, map_inv, Word.map_eval, map_pow]
  rfl

namespace Attach
open Monoid.Coprod
abbrev Pre (G : Type) [Group G] := Monoid.Coprod G (FreeGroup Unit)
def fresh : Pre G := inr (FreeGroup.of ())

variable (w : Word C) (c : C → G) (m : G)
def raw : Pre G := rel w (fun i => inl (c i)) (inl m) fresh
def R : Subgroup (Pre G) := Subgroup.normalClosure {raw w c m}
instance : (R w c m).Normal := by unfold R; infer_instance
/-- The new group. The quotient is by the normal closure of one relator. -/
abbrev Out := Pre G ⧸ R w c m
def proj : Pre G →* Out w c m := QuotientGroup.mk' _
def j : G →* Out w c m := (proj w c m).comp inl
def x : Out w c m := proj w c m fresh

lemma equation : rel w (fun i => j w c m (c i)) (j w c m m) (x w c m) = 1 := by
  have h : proj w c m (raw w c m) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [raw, map_rel] at h
  exact h

/-- A homomorphism extends iff the literal band equation has a solution. -/
theorem extends_iff (q : G →* H) :
    (∃ f : Out w c m →* H, f.comp (j w c m) = q) ↔
    ∃ X : H, rel w (fun i => q (c i)) (q m) X = 1 := by
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨f (x w c m), ?_⟩
    have h := congrArg f (equation w c m)
    rw [map_rel, map_one] at h
    exact h
  · rintro ⟨X,h⟩
    let p : Pre G →* H := lift q (FreeGroup.lift (fun _ : Unit => X))
    have hp : R w c m ≤ p.ker := by
      apply Subgroup.normalClosure_le_normal
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst a
      change p (raw w c m) = 1
      rw [raw, map_rel]
      simpa only [fresh, p, lift_apply_inl, lift_apply_inr, FreeGroup.lift.of] using h
    exact ⟨QuotientGroup.lift _ p hp, rfl⟩

end Attach
end BK
