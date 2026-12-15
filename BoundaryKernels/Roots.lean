import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.GroupTheory.Perm.Fin

/-!
For a fixed nonzero integer d we embed any group in one where every
element has a d-th root. At each step use a permutation of m layers,
applying left multiplication by g exactly once per circuit. Take the
direct limit of these injective steps. This implements the root extension
used in Lemma 2.2(ii), including negative last exponents.
-/
namespace BK.Root
open Equiv
variable {G : Type} [Group G] (m : ℕ)

abbrev Next (G : Type) := Perm (G × Fin (m+1))

def diag : G →* Next m G where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)
  map_one' := by
    apply Perm.ext
    rintro ⟨a,i⟩
    change ((1:G) * a, i) = (a,i)
    rw [one_mul]
  map_mul' a b := by
    apply Perm.ext
    rintro ⟨c,i⟩
    change ((a*b)*c,i) = (a*(b*c),i)
    rw [mul_assoc]

lemma faithful : Function.Injective (diag (G := G) m) := by
  intro a b h
  have hh := congrArg (fun t : Next m G => (t (1,0)).1) h
  change a * 1 = b * 1 at hh
  simpa using hh

def step (g : G) : Next m G where
  toFun t := if h : t.2.val < m then (t.1, ⟨t.2.val+1,by omega⟩) else (g*t.1,0)
  invFun t := if t.2.val = 0 then (g⁻¹*t.1,⟨m,by omega⟩)
    else (t.1,⟨t.2.val-1,by omega⟩)
  left_inv := by
    rintro ⟨a,i⟩
    dsimp
    split
    · simp
    · simp only [Fin.val_zero, if_true, inv_mul_cancel_left, Prod.mk.injEq, true_and]
      apply Fin.ext
      dsimp
      omega
  right_inv := by
    rintro ⟨a,i⟩
    dsimp
    split
    · simp
      exact (Fin.ext (by simp_all)).symm
    · rw [dif_pos (by dsimp; omega)]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))

lemma advance (g a : G) (i : ℕ) (hi : i ≤ m) :
    (step m g ^ i) (a,0) = (a,⟨i,by omega⟩) := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    change (if h : i < m then (a, (⟨i+1,by omega⟩ : Fin (m+1))) else (g*a,0)) = _
    rw [dif_pos (by omega : i < m)]

lemma full (g a : G) : (step m g ^ (m+1)) (a,0) = (g*a,0) := by
  rw [pow_succ', Perm.mul_apply, advance m g a m le_rfl]
  simp [step]

theorem root_step (g : G) : step m g ^ (m+1) = diag m g := by
  apply Perm.ext
  rintro ⟨a,i⟩
  change (step m g ^ (m+1)) (a,i) = (g*a,i)
  have h : (step m g ^ (m+1)) * (step m g ^ i.val) =
      (step m g ^ i.val) * (step m g ^ (m+1)) := by
    rw [← pow_add, ← pow_add, Nat.add_comm (m+1) i.val]
  have e := DFunLike.congr_fun h (a,0)
  rw [Perm.mul_apply, advance _ _ _ _ (Nat.le_of_lt_succ i.isLt),
      Perm.mul_apply, full, advance _ _ _ _ (Nat.le_of_lt_succ i.isLt)] at e
  exact e


def Level (m : ℕ) (G : Type) : ℕ → Type
  | 0 => G
  | i+1 => Next m (Level m G i)

instance levelGroup (i : ℕ) : Group (Level m G i) := by
  cases i with
  | zero => exact (inferInstance : Group G)
  | succ i => exact (inferInstance : Group (Next m (Level m G i)))

def up (i : ℕ) : Level m G i →* Level m G (i+1) := diag m

def chain (i j : ℕ) (h : i ≤ j) : Level m G i →* Level m G j :=
  Nat.leRecOn (C := fun t => Level m G i →* Level m G t) h
    (fun {t} u => (up m t).comp u) (MonoidHom.id _)

lemma chain_id (i : ℕ) : chain (G := G) m i i le_rfl = MonoidHom.id _ :=
  Nat.leRecOn_self _

lemma chain_succ {i j : ℕ} (h : i ≤ j) :
    chain (G := G) m i (j+1) (Nat.le.step h) = (up m j).comp (chain m i j h) := by
  unfold chain
  rw [Nat.leRecOn_succ h]

lemma chain_inj (i j : ℕ) (h : i ≤ j) :
    Function.Injective (chain (G := G) m i j h) := by
  induction j,h using Nat.le_induction with
  | base => rw [chain_id]; exact Function.injective_id
  | succ t ht ih =>
    rw [chain_succ m ht]
    exact (faithful m).comp ih

instance system : DirectedSystem (Level m G) (fun i j h => (chain m i j h : Level m G i →* _)) where
  map_self := by intro i x; rw [chain_id]; rfl
  map_map := by
    intro k j i h ij x
    induction k,ij using Nat.le_induction with
    | base => rw [chain_id]; rfl
    | succ k hk ih =>
      rw [chain_succ m hk, chain_succ m (h.trans hk), MonoidHom.comp_apply,
        MonoidHom.comp_apply, ih]

abbrev Limit (m : ℕ) (G : Type) [Group G] :=
  DirectLimit (Level m G) (chain (G := G) m)

noncomputable def embed : G →* Limit m G where
  toFun g := ⟦⟨0,g⟩⟧
  map_one' := (DirectLimit.one_def 0).symm
  map_mul' _ _ := (DirectLimit.mul_def ..).symm

lemma embed_injective : Function.Injective (embed (G := G) m) :=
  DirectLimit.mk_injective (chain m) (chain_inj m) 0

lemma root_limit (a : Limit m G) : ∃ b, b ^ (m+1) = a := by
  induction a using DirectLimit.induction with
  | ih i x =>
    refine ⟨⟦⟨i+1,step m x⟩⟧,?_⟩
    rw [DirectLimit.npow_def, DirectLimit.eq_of_le (f := chain (G := G) m)
      ⟨i,x⟩ (i+1) (Nat.le_succ i)]
    have h1 : chain (G := G) m i (i+1) (Nat.le_succ i) x = diag m x := by
      rw [chain_succ m (le_refl i),chain_id]
      rfl
    exact congrArg (fun b : Level m G (i+1) =>
      (⟦⟨i+1,b⟩⟧ : Limit m G)) ((root_step m x).trans h1.symm)

/-- A single overgroup where the root operation can be used repeatedly. -/
theorem envelope (G : Type) [Group G] (d : ℤ) (hd : d ≠ 0) :
    ∃ (K : Type) (_ : Group K) (ι : G →* K),
      Function.Injective ι ∧ ∀ a : K, ∃ b, b ^ d = a := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hd)
  refine ⟨Limit m G, inferInstance, embed m, embed_injective m, ?_⟩
  intro a
  obtain ⟨b,hb⟩ := root_limit m a
  rcases Int.natAbs_eq d with pos|neg
  · exact ⟨b,by rw [pos,hm,zpow_natCast]; exact hb⟩
  · exact ⟨b⁻¹,by rw [neg,hm,zpow_neg,zpow_natCast,inv_pow,inv_inv]; exact hb⟩

end BK.Root
