import BoundaryKernels.RegularLevels

/-! Morse classification for the *rounded* surfaces. The central graph
is rational, so its Hessian must be checked again after the slide. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

open Timing
variable (i : Bool)
def base (p : D) : ℝ := if i then 1+p.1^2+p.2^2 else 1-p.2^2
def factor (p : D) := 2/base i p
def graph (p : D) := 1/2 + (height i p - 1/2)*factor i p

lemma bs : ContDiff ℝ ∞ (base i) := by
  cases i
  · exact contDiff_const.sub (contDiff_snd.pow 2)
  · exact (contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)
lemma b0 : base i 0 = 1 := by simp [base]
lemma f0 : factor i 0 = 2 := by simp [factor,b0]
lemma h0 : height i 0 = 1/2 := by norm_num [height]
lemma g0 : graph i 0 = 1/2 := by rw [graph,h0,sub_self,zero_mul,add_zero]
lemma fs {p : D} (e : base i p ≠ 0) : ContDiffAt ℝ ∞ (factor i) p :=
  contDiffAt_const.div (bs i).contDiffAt e
lemma fs0 : ContDiffAt ℝ ∞ (factor i) 0 := fs i (by rw [b0];norm_num)
lemma gs : ContDiffAt ℝ ∞ (graph i) 0 :=
  contDiffAt_const.add (((heights i).contDiffAt.sub contDiffAt_const).mul (fs0 i))

lemma central_graph (c : Size) :
    ∀ᶠ p : D × ℝ in 𝓝 (0,1/2), eqn c i p.1.1 p.1.2 p.2 = 0 ↔ p.2 = graph i p.1 := by
  have h (f : D × ℝ → ℝ) (cf : Continuous f) (u : f (0,1/2) = 0) :
      ∀ᶠ p in 𝓝 ((0,1/2) : D × ℝ), f p < 1/2 :=
    (cf.continuousAt.eventually (gt_mem_nhds (by rw [u];norm_num : f (0,1/2) < 1/2)))
  have t : ∀ᶠ p in 𝓝 ((0,1/2) : D × ℝ), p.2 ∈ Ioo (3/8:ℝ) (5/8) :=
    continuousAt_snd.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [t,h (fun p => p.1.1^2) (by fun_prop) (by simp),
    h (fun p => p.1.2^2) (by fun_prop) (by simp)] with p hp x z
  have a := affine hp.1.le hp.2.le
  cases i
  · simp only [eqn,handle,Bool.false_eq_true,if_false,a,graph,height,Split.Ends.s,
      factor,base]
    rw [on (by linarith),eq_comm (a:=p.2),←eq_sub_iff_add_eq']
    field_simp [(show 1-p.1.2^2 ≠ 0 by linarith)]
    constructor <;> intro e <;> linarith
  simp only [eqn,addTop,if_true,a,graph,height,Split.Ends.s,factor,base,
    lip_off c (x.le.trans c.lo),lip_off c (z.le.trans c.lo)]
  rw [eq_comm (a:=p.2),←eq_sub_iff_add_eq']
  field_simp [(show 1+p.1.1^2+p.1.2^2 ≠ 0 by positivity)]
  constructor <;> intro e <;> linarith

lemma grad_eq :
    fderiv ℝ (graph i) =ᶠ[𝓝 0] fun p =>
      (height i p-1/2) • fderiv ℝ (factor i) p + factor i p • Hess i p := by
  have w : ∀ᶠ p in 𝓝 (0 : D), base i p ≠ 0 :=
    (bs i).continuous.continuousAt.eventually (isOpen_ne.mem_nhds (by simp [b0] : base i 0 ≠ 0))
  filter_upwards [w] with p hp
  exact ((((grad i p).sub_const (1/2)).mul
    ((fs i hp).differentiableAt (by simp)).hasFDerivAt).const_add (1/2)).fderiv

lemma grad_zero : fderiv ℝ (graph i) 0 = 0 := by
  rw [(grad_eq i).eq_of_nhds,h0,sub_self,zero_smul,map_zero,smul_zero,add_zero]

theorem hessian : fderiv ℝ (fderiv ℝ (graph i)) 0 = (2:ℝ) • Hess i := by
  have e : ContDiffAt ℝ ∞ (fderiv ℝ (factor i)) 0 :=
    (fs0 i).fderiv_right (by simp)
  have j := ((fs0 i).differentiableAt (by simp)).hasFDerivAt
  have k := (((grad i 0).sub_const (1/2)).smul
    (e.differentiableAt (by simp)).hasFDerivAt).add (j.smul (Hess i).hasFDerivAt)
  rw [(grad_eq i).fderiv_eq,k.fderiv,h0,f0]
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  simp

lemma signature (v : D) :
    fderiv ℝ (fderiv ℝ (graph i)) 0 v v = (Split.Ends.s i*v.1^2+v.2^2)/2 := by
  rw [hessian]
  change (2:ℝ) * Hess i v v = _
  have k := Timing.signature i 0 v
  rw [Timing.second] at k
  linarith
lemma nondegenerate : Function.Injective (fderiv ℝ (fderiv ℝ (graph i)) 0) := by
  rw [hessian]
  intro x y k
  apply Timing.nondegenerate i
  exact smul_right_injective (D →L[ℝ] ℝ) (by norm_num : (2:ℝ) ≠ 0) k

end BK.Geo.Round
