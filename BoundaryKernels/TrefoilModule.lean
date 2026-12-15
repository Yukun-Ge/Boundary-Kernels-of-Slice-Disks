import BoundaryKernels.Modular
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.Linarith

/-! The rational Alexander module of the algebraic trefoil presentation. -/
noncomputable section
namespace BK.Rational
open Polynomial Aff
attribute [local instance] pid

def cycl : ℚ[X] := X^2-X+1
def p : L := (t:L)^2-(t:L)+1

theorem quad : Irreducible cycl := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have d : (X^2-X:ℚ[X]).degree = ↑(2:ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
      rw [degree_X,degree_X_pow];decide
    have e : cycl.degree = ↑(2:ℕ) := by
      rw [cycl,degree_add_eq_left_of_degree_lt,d]
      rw [degree_one,d];decide
    rw [natDegree_eq_of_degree_eq_some e];decide
  · intro x h
    simp [IsRoot,cycl] at h
    nlinarith [sq_nonneg (2*x-1)]

theorem irr : Irreducible p := by
  have he : algebraMap ℚ[X] L cycl = p := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent,cycl,map_add,map_sub,map_pow,
      toLaurent_X,map_one];rfl
  rw [←he]
  apply Prime.irreducible
  apply local_prime _ quad.prime
  intro h
  obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp h
  obtain ⟨n,f,hf⟩ := LaurentPolynomial.exists_T_pow r
  have hv : cycl ∣ X^n := by
    refine ⟨f,Polynomial.toLaurent_injective ?_⟩
    rw [toLaurent_X_pow,map_mul,hf,←mul_assoc,
      ← LaurentPolynomial.algebraMap_eq_toLaurent,←hr,one_mul]
  have hd := quad.dvd_symm irreducible_X (quad.prime.dvd_of_dvd_pow hv)
  obtain ⟨u,hu⟩ := hd
  have hz := congrArg (Polynomial.eval 0) hu
  simp [cycl] at hz

def ideal (r : L) : Ideal L := Ideal.span {r}
abbrev Cyc (r : L) := L ⧸ ideal r
def gen (r : L) : Cyc r := (ideal r).mkQ 1
theorem vanish (r a : L) : a • gen r = 0 ↔ r ∣ a := by
  rw [gen,←map_smul,smul_eq_mul,mul_one,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,ideal,Ideal.mem_span_singleton]
theorem spans_cyc (r : L) (a : Cyc r) : ∃ s : L, a = s • gen r := by
  obtain ⟨s,rfl⟩ := (ideal r).mkQ_surjective a
  exact ⟨s,by rw [gen,←map_smul,smul_eq_mul,mul_one]⟩
theorem killed (r : L) (a : Cyc r) : r • a = 0 := by
  obtain ⟨s,rfl⟩ := spans_cyc r a
  rw [smul_comm,(vanish r r).mpr dvd_rfl,smul_zero]
theorem neq : gen p ≠ 0 := fun h =>
  irr.not_isUnit (isUnit_of_dvd_one ((vanish p 1).mp (by rw [one_smul,h])))

variable {D : Type} [AddCommGroup D] [Module L D]
theorem evaluate (r : L) (a : D) (h : r • a = 0) :
    ∃ f : Cyc r →ₗ[L] D, f (gen r) = a := by
  let l : L →ₗ[L] D := LinearMap.id.smulRight a
  have he : ideal r ≤ LinearMap.ker l := by
    rw [ideal,Ideal.span_le,Set.singleton_subset_iff]
    exact h
  exact ⟨(ideal r).liftQ l he,by change (1:L) • a = a; exact one_smul L a⟩

def N (a : D) : Aff L D := shift a * scale t

theorem braid (a : D) :
    scale t * N a * scale t = N a * scale t * N a ↔ p • a = 0 := by
  have eq : (t:L) • a = a + ((t:L)*(t:L)) • a ↔ p • a = 0 := by
    rw [p,add_smul,sub_smul,one_smul,pow_two]
    constructor
    · intro h; rw [h]; abel
    · intro h
      apply sub_eq_zero.mp
      rw [← neg_eq_zero]
      convert h using 1
      abel
  have left : (scale t * N a * scale t : Aff L D).v = (t:L) • a := by
    change (0:D) + (t:L) • (shift a * scale t : Aff L D).v + _ • (0:D) = _
    rw [Aff.read,zero_add,smul_zero,add_zero]
  have right : (N a * scale t * N a : Aff L D).v = a + ((t:L)*(t:L)) • a := by
    change (shift a * scale t : Aff L D).v + _ • (0:D) +
      (↑((1*t)*t):L) • (shift a * scale t : Aff L D).v = _
    rw [Aff.read,smul_zero,add_zero,one_mul,Units.val_mul]
  rw [←eq,←left,←right]
  exact ⟨fun h => congrArg Aff.v h,fun h => Aff.ext h
    (show t*(1*t)*t = (1*t)*t*(1*t) by simp)⟩

open Square
def paint : T →* Aff L (Cyc p) := rep _ _ ((braid _).mpr (killed p (gen p)))

theorem model : Represents μ t paint := by
  refine ⟨rep_mu _ _ _,?_⟩
  intro D _ _ q hq
  have hv : (q ν).u = t := by
    have hu := DFunLike.congr_fun (slope_eq meridian hq) ν
    have hw : meridian.wind ν = Multiplicative.ofAdd (1:ℤ) := by
      change exp ν = _;simp [exp]
    rw [MonoidHom.comp_apply _ meridian.wind,hw] at hu
    exact hu.trans (zpow_one _)
  have hn : q ν = N (q ν).v :=
    Aff.ext (Aff.read (q ν).v t).symm (hv.trans (one_mul _).symm)
  have h := congrArg q relation
  simp only [map_mul,hq] at h
  rw [hn] at h
  obtain ⟨f,hf⟩ := evaluate _ _ ((braid _).mp h)
  refine ⟨f,?_,?_⟩
  · apply PresentedGroup.ext
    intro j
    cases j
    · change linear f (paint μ) = q μ
      rw [paint,rep_mu,base,hq]
    · change linear f (paint ν) = q ν
      rw [paint,rep_nu,N,map_mul,base,hn]
      change N (f (gen p)) = N _
      rw [hf]
  · intro g hg
    have h' := congrArg (fun ψ : T →* Aff L D => (ψ ν).v) hg
    change g (paint ν).v = (q ν).v at h'
    rw [paint,rep_nu,N,Aff.read] at h'
    apply LinearMap.ext
    intro x
    obtain ⟨s,rfl⟩ := spans_cyc _ x
    rw [map_smul,map_smul,h',hf]
end BK.Rational
