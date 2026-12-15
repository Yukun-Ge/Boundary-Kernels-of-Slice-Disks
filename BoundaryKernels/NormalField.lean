import BoundaryKernels.Fusion

/-! Complete the two strip coordinates to a three-dimensional system
by taking a ninety degree rotation of the horizontal tangent. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Topology unitInterval
namespace BK.Geo.Tubular
open Arc

def turn (p : E) : E := ((-p.1.2,p.1.1),0)
def axis : E := ((0,0),1)
def T := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
def Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
def Z := ContinuousLinearMap.snd ℝ D ℝ
def J (v : E) : E →L[ℝ] E := T.smulRight v + Y.smulRight (turn v) + Z.smulRight axis
theorem j_inj {v : E} (h : v.1 ≠ 0) : Function.Injective (J v) := by
  have zero (p : E) (e : J v p = 0) : p = 0 := by
    have a := congrArg (fun t : E => t.1.1) e
    have b := congrArg (fun t : E => t.1.2) e
    have c := congrArg (fun t : E => t.2) e
    change p.1.1 * v.1.1 + p.1.2 * (-v.1.2) + p.2 * 0 = 0 at a
    change p.1.1 * v.1.2 + p.1.2 * v.1.1 + p.2 * 0 = 0 at b
    change p.1.1 * v.2 + p.1.2 * 0 + p.2 * 1 = 0 at c
    have ne : v.1.1 ^ 2 + v.1.2 ^ 2 ≠ 0 := by
      intro u
      apply h
      exact Prod.ext (show v.1.1 = 0 by nlinarith [sq_nonneg v.1.2])
        (show v.1.2 = 0 by nlinarith [sq_nonneg v.1.1])
    have x : p.1.1 = 0 := (mul_eq_zero.mp (show p.1.1 * (v.1.1^2 + v.1.2^2) = 0 by
      linear_combination v.1.1 * a + v.1.2 * b)).resolve_right ne
    have y : p.1.2 = 0 := (mul_eq_zero.mp (show p.1.2 * (v.1.1^2 + v.1.2^2) = 0 by
      linear_combination v.1.1 * b - v.1.2 * a)).resolve_right ne
    exact Prod.ext (Prod.ext x y) (show p.2 = 0 by simpa [x] using c)
  intro x y e
  exact sub_eq_zero.mp (zero _ (by rw [map_sub,e,sub_self]))

def coord (f : ℝ → E) (p : E) : E :=
  f p.1.1 + p.1.2 • turn (deriv f p.1.1) + p.2 • axis
variable {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
lemma zero (f : ℝ → E) (t : ℝ) : coord f (Fusion.line t) = f t := by simp [coord,Fusion.line]
lemma atSheet (f : ℝ → E) (t z : ℝ) : coord f ((t,0),z) = sheet f (t,z) := by
  ext <;> simp [coord,sheet,axis]

include hf in
theorem normal : ContDiff ℝ ∞ (fun t => turn (deriv f t)) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  exact (hd.fst.snd.neg.prodMk hd.fst.fst).prodMk contDiff_const
include hf in
theorem smooth : ContDiff ℝ ∞ (coord f) := by
  exact ((hf.comp contDiff_fst.fst).add
    (contDiff_fst.snd.smul ((normal hf).comp contDiff_fst.fst))).add
    (contDiff_snd.smul contDiff_const)

include hf in
theorem tangent (t : ℝ) :
    HasFDerivAt (coord f) (J (deriv f t)) (Fusion.line t) := by
  let p := Fusion.line t
  have a := ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.hasFDerivAt
  have b := ((contDiff_infty_iff_deriv.mp (normal hf)).1 t).hasDerivAt.hasFDerivAt
  have e := ((a.comp p (T.hasFDerivAt (x:=p))).add
    ((Y.hasFDerivAt (x:=p)).smul (b.comp p (T.hasFDerivAt (x:=p))))).add
    ((Z.hasFDerivAt (x:=p)).smul_const axis)
  rw [show Y p = 0 from rfl,zero_smul,zero_add] at e
  exact e

def localGood (F : E → E) (x : E) :=
  ∃ U ∈ 𝓝 x, InjOn F U ∧ ∀ y ∈ U, map F (𝓝 y) = 𝓝 (F y)
include hf in
theorem good (t : ℝ) (h : (deriv f t).1 ≠ 0) :
    localGood (coord f) (Fusion.line t) := by
  let e := (LinearEquiv.ofInjectiveEndo (J (deriv f t)).toLinearMap
    (j_inj h)).toContinuousLinearEquiv
  have u : HasFDerivAt (coord f) (e : E →L[ℝ] E) (Fusion.line t) := tangent hf t
  have v := (smooth hf).contDiffAt.hasStrictFDerivAt' u (by simp)
  let k := v.toPartialHomeomorph (coord f)
  exact ⟨k.source,k.open_source.mem_nhds v.mem_toPartialHomeomorph_source,
    k.injOn,fun _ hy => k.map_nhds_eq hy⟩
end BK.Geo.Tubular
