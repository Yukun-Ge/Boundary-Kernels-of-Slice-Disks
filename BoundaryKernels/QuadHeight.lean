import BoundaryKernels.HalfChart

/-! Normal forms on the parameter plane, including the gradient and
the actual second Fréchet derivative. True denotes the birth. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Timing
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Split.Ends

def height (i : Bool) (p : D) := (4 + s i*p.1^2 + p.2^2)/8
def dx := ContinuousLinearMap.fst ℝ ℝ ℝ
def dz := ContinuousLinearMap.snd ℝ ℝ ℝ
def Hess (i : Bool) : D →L[ℝ] D →L[ℝ] ℝ :=
  ((s i/4) • dx).smulRight dx + ((1/4:ℝ) • dz).smulRight dz

variable (i : Bool)

lemma heights : ContDiff ℝ ∞ (height i) :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))).add
    (contDiff_snd.pow 2)).div_const _

lemma grad (p : D) : HasFDerivAt (height i) (Hess i p) p := by
  have f := dx.hasFDerivAt (x:=p)
  have g := dz.hasFDerivAt (x:=p)
  have a := (((hasFDerivAt_const (𝕜:=ℝ) (4:ℝ) p).add
    ((f.mul f).const_smul (s i))).add (g.mul g)).const_smul (1/8:ℝ)
  have e : height i = fun q : D =>
      (1/8:ℝ) • (4 + s i • (dx q * dx q) + dz q * dz q) := by
    funext x;simp [height,dx,dz];ring
  rw [e]
  have eq : Hess i p = (1/8:ℝ) • ((0 : D →L[ℝ] ℝ) + s i • (dx p • dx + dx p • dx) +
      (dz p • dz + dz p • dz)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Hess,dx,dz]
    ring
  rw [eq]
  exact a

lemma gradient : fderiv ℝ (height i) = Hess i := funext fun p => (grad i p).fderiv
lemma second (p : D) : fderiv ℝ (fderiv ℝ (height i)) p = Hess i := by
  rw [gradient]
  exact (Hess i).hasFDerivAt.fderiv

lemma nondegenerate : Function.Injective (Hess i) := by
  intro p q e
  have x := DFunLike.congr_fun e ((1,0) : D)
  have y := DFunLike.congr_fun e ((0,1) : D)
  simp [Hess,dx,dz] at x y
  apply Prod.ext
  · cases i <;> simp [s] at x <;> linarith
  · linarith

theorem critical (p : D) : fderiv ℝ (height i) p = 0 ↔ p = 0 := by
  rw [gradient]
  exact (nondegenerate i).eq_iff' (map_zero _)

lemma signature (p v : D) :
    fderiv ℝ (fderiv ℝ (height i)) p v v = (s i * v.1^2 + v.2^2)/4 := by
  rw [second]
  simp [Hess,dx,dz]
  ring

lemma bounds {x z : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1) :
    height i (x,z) ∈ Ioo (0:ℝ) 1 := by
  have a : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have b : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
  cases i <;> simp [height,s] <;> constructor <;> nlinarith

end BK.Geo.Timing
