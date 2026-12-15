import BoundaryKernels.Embedding
import BoundaryKernels.Forward

/-!
The second class of band words, with a single highest-index power block.
We use the same semidirect product as before but reverse the sign of the
shift to implement the forward recursion. The group of values is enlarged
once using Root.envelope. The resulting map from the original group is faithful.
-/
namespace BK.Forward
open Filter Delay
variable {G K : Type} [Group G] [Group K]

def gen (m x : G) (j : ℕ) : G := m ^ j * (x * m⁻¹) * (m ^ j)⁻¹
def word (c : ℕ → ℤ) (r : ℕ) (d : ℤ) (m b x : G) : G :=
  blocks c (gen m x) r * (gen m x r) ^ d * b
def relation (c : ℕ → ℤ) (r : ℕ) (d : ℤ) (m b x : G) : G :=
  x * word c r d m b x * m⁻¹ * (word c r d m b x)⁻¹

theorem map_relation (p : G →* K) (c : ℕ → ℤ) (r : ℕ) (d : ℤ) (m b x : G) :
    p (relation c r d m b x) = relation c r d (p m) (p b) (p x) := by
  simp only [relation, word, map_mul, map_inv, map_zpow, map_blocks, gen, map_pow]
  rfl

def place (ι : G →* K) (e : G →* Delay.Z) : G →* Model K where
  toFun g := ⟨Germ.const (ι g), (e g)⁻¹⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change (Germ.const (ι 1) : Seq K) = 1
      rw [map_one]; rfl
    · change (e 1)⁻¹ = 1
      simp
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change (Germ.const (ι (a*b)) : Seq K) = Germ.const (ι a * ι b)
      rw [map_mul]
    · change (e (a*b))⁻¹ = (e a)⁻¹ * (e b)⁻¹
      rw [map_mul, mul_inv_rev, mul_comm]

theorem place_injective (ι : G →* K) (e : G →* Delay.Z) (hi : Function.Injective ι) :
    Function.Injective (place ι e) := by
  intro x y h
  apply hi
  exact Germ.const_inj (l := (atTop : Filter ℤ)) |>.mp
    (congrArg SemidirectProduct.left h)

variable (ι : G →* K) (e : G →* Delay.Z) (m : G)

lemma shift (g : G) (a : ℤ → K) :
    place ι e g * seqHom a * (place ι e g)⁻¹ =
      seqHom (fun n => ι g * a (n + (e g).toAdd) * (ι g)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · change Germ.ofFun (l := (atTop : Filter ℤ)) (fun n => ι g * a (n - -(e g).toAdd)) =
      Germ.ofFun (fun n => ι g * a (n + (e g).toAdd) * (ι g)⁻¹ * ι g)
    simp only [sub_neg_eq_add, inv_mul_cancel_right]
  · change (e g)⁻¹ * 1 = 1 * (e g)⁻¹
    simp

lemma generator (hm : e m = Multiplicative.ofAdd (1:ℤ)) (a : ℤ → K) (j : ℕ) :
    gen (place ι e m) (seqHom a * place ι e m) j = seqHom (val (ι m) a j) := by
  rw [gen, mul_inv_cancel_right, ← map_pow, shift, map_pow, map_pow, hm]
  simp [val]
  rfl

variable (c : ℕ → ℤ) (r : ℕ) (d : ℤ) (b : G)

lemma seq_blocks (a : ℕ → ℤ → K) :
    blocks c a r = (fun n => blocks c (fun j => a j n) r) := by
  induction r with
  | zero => rfl
  | succ t ih =>
    funext n
    rw [blocks, blocks, ih]
    rfl

lemma read (hm : e m = Multiplicative.ofAdd (1:ℤ)) (hb : e b = 1) (a : ℤ → K) :
    word c r d (place ι e m) (place ι e b) (seqHom a * place ι e m) =
      seqHom (readW c (ι m) (ι b) r d a) := by
  have hb' : place ι e b = seqHom (fun _ : ℤ => ι b) := by
    apply SemidirectProduct.ext
    · rfl
    · change (e b)⁻¹ = 1
      rw [hb,inv_one]
  rw [word, funext (generator ι e m hm a), ← map_blocks, hb', ← map_zpow,
      ← map_mul, ← map_mul, seq_blocks]
  rfl

theorem has_solution (hm : e m = Multiplicative.ofAdd (1:ℤ)) (hb : e b = 1)
    (hr : ∀ g : K, ∃ x, x ^ d = g) :
    ∃ X : Model K, relation c r d (place ι e m) (place ι e b) X = 1 := by
  choose root hroot using hr
  let a := stream c (ι m) (ι b) r d root
  let w := readW c (ι m) (ι b) r d a
  have h : seqHom a * seqHom (fun n => ι m * w (n+1) * (ι m)⁻¹) = seqHom w := by
    rw [← map_mul]
    exact seq_congr _ _ ((eventually_ge_atTop (0:ℤ)).mono
      (recurrence c (ι m) (ι b) r d root hroot))
  refine ⟨seqHom a * place ι e m, ?_⟩
  rw [relation, read ι e m c r d b hm hb, mul_inv_eq_one,
      mul_assoc (seqHom a), mul_assoc (seqHom a), shift, hm]
  exact h

open Monoid.Coprod
def raw : Attach.Pre G := relation c r d (inl m) (inl b) Attach.fresh
def R : Subgroup (Attach.Pre G) := Subgroup.normalClosure {raw m c r d b}
instance : (R m c r d b).Normal := by unfold R; infer_instance

abbrev Out := Attach.Pre G ⧸ R m c r d b
def j : G →* Out m c r d b := (QuotientGroup.mk' _).comp inl

/-- Lemma 2.2(ii). The coefficient d = c_r can be any nonzero integer. -/
theorem injective (hm : e m = Multiplicative.ofAdd (1:ℤ)) (hb : e b = 1) (hd : d ≠ 0) :
    Function.Injective (j m c r d b) := by
  obtain ⟨L,gL,f,hf,hr⟩ := Root.envelope G d hd
  obtain ⟨X,hX⟩ := has_solution f e m c r d b hm hb hr
  let p : Attach.Pre G →* Model L := lift (place f e) (FreeGroup.lift (fun _ : Unit => X))
  have hk : R m c r d b ≤ p.ker := by
    apply Subgroup.normalClosure_le_normal
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    change p (raw m c r d b) = 1
    rw [raw, map_relation]
    simpa only [Attach.fresh,p,lift_apply_inr,lift_apply_inl,FreeGroup.lift.of] using hX
  let P := QuotientGroup.lift _ p hk
  intro x y h
  exact place_injective f e hf (congrArg P h)

theorem kernel {B : Type} [Group B] (hm : e m = Multiplicative.ofAdd (1:ℤ)) (hb : e b = 1)
    (hd : d ≠ 0) (i : B →* G) :
    ((j m c r d b).comp i).ker = i.ker := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply,
    ← map_one (j m c r d b), (injective e m c r d b hm hb hd).eq_iff]

end BK.Forward
