import BoundaryKernels.Ordered
import BoundaryKernels.Family

/-! Normalized affine representations linearize the actual ordered band relation. -/
namespace BK
structure Aff (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] where
  v : A
  u : Rˣ

namespace Aff
variable {R A D : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D]

@[ext] theorem ext {a b : Aff R A} (h : a.v = b.v) (g : a.u = b.u) : a = b := by
  cases a; cases b; congr

instance : Group (Aff R A) where
  one := ⟨0,1⟩
  mul x y := ⟨x.v + (x.u:R) • y.v, x.u*y.u⟩
  inv x := ⟨-((↑x.u⁻¹:R) • x.v), x.u⁻¹⟩
  one_mul x := ext (show 0 + (↑(1:Rˣ):R) • x.v = x.v by simp) (one_mul _)
  mul_one x := ext (show x.v + (x.u:R) • (0:A) = x.v by simp) (mul_one _)
  mul_assoc x y z := ext
    (show x.v + (x.u:R) • y.v + (↑(x.u*y.u):R) • z.v =
      x.v + (x.u:R) • (y.v + (y.u:R) • z.v) by simp [add_assoc, smul_add, mul_smul])
    (mul_assoc _ _ _)
  inv_mul_cancel x := ext (neg_add_cancel ((↑x.u⁻¹:R) • x.v)) (inv_mul_cancel _)

def linear (h : A →ₗ[R] D) : Aff R A →* Aff R D where
  toFun x := ⟨h x.v,x.u⟩
  map_one' := ext (map_zero h) rfl
  map_mul' x y := ext (by change h (x.v + (x.u:R) • y.v) = h x.v + (x.u:R) • h y.v
                          rw [map_add,map_smul]) rfl

def slope : Aff R A →* Rˣ where
  toFun := u
  map_one' := rfl
  map_mul' _ _ := rfl

def scale : Rˣ →* Aff R A where
  toFun t := ⟨0,t⟩
  map_one' := rfl
  map_mul' t s := ext (show (0:A) = 0 + (t:R) • 0 by simp) rfl

def shift (a : A) : Aff R A := ⟨a,1⟩

theorem mul_shift (a b : A) : (shift a * shift b : Aff R A) = shift (a+b) :=
  ext (show a + ((1:Rˣ):R) • b = a+b by simp) (one_mul _)

theorem zshift (a : A) (d : ℤ) : (shift a : Aff R A) ^ d = shift ((d:R) • a) := by
  let f : A →+ Additive (Aff R A) :=
    { toFun := fun x => Additive.ofMul (shift x)
      map_zero' := rfl
      map_add' := fun x y => congrArg Additive.ofMul (mul_shift x y).symm }
  rw [Int.cast_smul_eq_zsmul]
  exact congrArg Additive.toMul (map_zsmul f d a).symm

theorem across (t : Rˣ) (a : A) :
    scale t * shift a * (scale t)⁻¹ = (shift ((t:R) • a) : Aff R A) := by
  rw [← map_inv]
  exact ext (show (0:A) + (t:R) • a + ((↑(t*1)):R) • 0 = (t:R) • a by simp)
    (show t * 1 * t⁻¹ = 1 by simp)

theorem gen (t : Rˣ) (a : A) (n : ℕ) :
    Forward.gen (scale t) (shift a * scale t) n =
      (shift ((t:R)^n • a) : Aff R A) := by
  rw [Forward.gen, mul_inv_cancel_right, ← map_pow, across, Units.val_pow_eq_pow_val]

theorem blocks (t : Rˣ) (a : A) (c : ℕ → ℤ) (r : ℕ) :
    Forward.blocks c (Forward.gen (scale t) (shift a * scale t)) r =
      (shift ((∑ j ∈ Finset.range r, (c j:R) * (t:R)^j) • a) : Aff R A) := by
  induction r with
  | zero => rw [Finset.range_zero,Finset.sum_empty,zero_smul]; rfl
  | succ r ih =>
    rw [Forward.blocks, ih, gen, zshift, mul_shift, Finset.sum_range_succ,add_smul,mul_smul]

def poly (t : Rˣ) (c : ℕ → ℤ) (r : ℕ) (d : ℤ) :=
  (∑ j ∈ Finset.range r, (c j:R) * (t:R)^j) + (d:R) * (t:R)^r

theorem relation (t : Rˣ) (a y : A) (c : ℕ → ℤ) (r : ℕ) (d : ℤ) :
    Forward.relation c r d (scale t) (shift y) (shift a * scale t) = (1 : Aff R A) ↔
      (1 - (1-(t:R)) * poly t c r d) • a = (1-(t:R)) • y := by
  rw [Forward.relation,Forward.word,blocks,gen,zshift,mul_shift,mul_shift,
    mul_inv_eq_one, mul_assoc (shift a),mul_assoc (shift a),across,mul_shift]
  have inj : Function.Injective (shift : A → Aff R A) := fun _ _ h => congrArg v h
  rw [inj.eq_iff]
  simp only [poly,sub_smul,one_smul,add_smul,mul_smul,smul_add]
  constructor <;> intro h <;> exact sub_eq_zero.mp (by
    rw [← sub_eq_zero] at h
    convert h using 1; abel)

end Aff
end BK
