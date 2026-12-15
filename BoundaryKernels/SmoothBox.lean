import BoundaryKernels.Fit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smoothness of the *actual* surgery chart and its inverse on
open sets containing the entire closed tile, including all four edges. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Tubular
open Arc
set_option maxHeartbeats 800000
variable {Ω : Set E} {f : ℝ → E} {r : ℝ}

def SmoothBox (a : Cuff.Box Ω) : Prop :=
  ∃ W : Set E, IsOpen W ∧ Cuff.tile ⊆ W ∧ IsOpen (a.q '' W) ∧
    ContDiffOn ℝ ∞ a.q W ∧ ContDiffOn ℝ ∞ (Function.invFun a.q) (a.q '' W) ∧
    (∀ x ∈ W, Function.invFun a.q (a.q x) = x) ∧
    ∀ y ∈ a.q '' W, a.q (Function.invFun a.q y) = y

def affine (r : ℝ) (p : E) : E := (((p.1.1+1)/2,r/3*p.1.2),r/3*p.2)
def diag (r : ℝ) : E →L[ℝ] E :=
  (((1/2:ℝ) • T).prod ((r/3) • Y)).prod ((r/3) • Z)
lemma diag_inj (hr : 0 < r) : Function.Injective (diag r) := by
  intro x y e
  have ne : r/3 ≠ 0 := by positivity
  have h : (((1/2:ℝ)*x.1.1,r/3*x.1.2),r/3*x.2) =
      (((1/2:ℝ)*y.1.1,r/3*y.1.2),r/3*y.2) := e
  simp only [Prod.ext_iff] at h
  exact Prod.ext (Prod.ext (by linarith [h.1.1]) (mul_left_cancel₀ ne h.1.2)) (mul_left_cancel₀ ne h.2)

lemma affine_smooth (r : ℝ) : ContDiff ℝ ∞ (affine r) :=
  (((contDiff_fst.fst.add contDiff_const).div_const _).prodMk
    (contDiff_const.mul contDiff_fst.snd)).prodMk (contDiff_const.mul contDiff_snd)
lemma linear_part (r : ℝ) (p : E) : HasFDerivAt (affine r) (diag r) p := by
  have h : affine r = fun x => diag r x + (((1/2:ℝ),0),0) := by
    funext x
    change (((x.1.1+1)/2,r/3*x.1.2),r/3*x.2) =
      (((1/2:ℝ)*x.1.1+1/2,r/3*x.1.2+0),r/3*x.2+0)
    simp;ring
  rw [h]
  exact (diag r).hasFDerivAt.add_const _

lemma full_tangent (hf : ContDiff ℝ ∞ f) (t z : ℝ) :
    HasFDerivAt (coord f) (J (deriv f t)) ((t,0),z) := by
  let p : E := ((t,0),z)
  have a := ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.hasFDerivAt
  have b := ((contDiff_infty_iff_deriv.mp (normal hf)).1 t).hasDerivAt.hasFDerivAt
  have e := ((a.comp p (T.hasFDerivAt (x:=p))).add
    ((Y.hasFDerivAt (x:=p)).smul (b.comp p (T.hasFDerivAt (x:=p))))).add
    ((Z.hasFDerivAt (x:=p)).smul_const axis)
  rw [show Y p = 0 from rfl,zero_smul,zero_add] at e
  exact e

lemma unit_tile (g : Spine Ω f) (hr : 0 < r) {p : E} (hp : p ∈ Cuff.tile) :
    IsUnit (fderiv ℝ (coord f ∘ affine r) p) := by
  let v := deriv f ((p.1.1+1)/2)
  have u : HasFDerivAt (coord f) (J v) (affine r p) := by
    rw [affine,hp.2.1,mul_zero]
    exact full_tangent g.smooth _ _
  rw [(u.comp p (linear_part r p)).fderiv]
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  exact (LinearEquiv.ofInjectiveEndo ((J v).comp (diag r)).toLinearMap
    ((j_inj (g.tangent ((p.1.1+1)/2))).comp (diag_inj hr) :
      Function.Injective ((J v).comp (diag r)).toLinearMap)).bijective

def cube (r : ℝ) : Set E := (Ioo (-edge r) (edge r) ×ˢ Ioo (-edge r) (edge r)) ×ˢ
  Ioo (-edge r) (edge r)
lemma cube_open (r : ℝ) : IsOpen (cube r) := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
lemma cube_mem (hr : 0 < r) : Cuff.tile ⊆ cube r := by
  intro p hp
  obtain ⟨⟨l,u⟩,z,⟨s,t⟩⟩ := hp
  have e : 1 < edge r := by unfold edge;rw [abs_of_pos hr];linarith
  exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,⟨by linarith,by linarith⟩⟩
lemma fit_cube (r : ℝ) : EqOn (fit r) (affine r) (cube r) := by
  intro p hp
  change ((stretch r p.1.1,reduce r p.1.2),reduce r p.2) = _
  rw [stretch,reduce,reduce,broad (Ioo_subset_Icc_self hp.1.1),
    broad (Ioo_subset_Icc_self hp.1.2),broad (Ioo_subset_Icc_self hp.2)]
  rfl

lemma inverse_smooth (a : Cuff.Box Ω) {p : E} (c : ContDiffAt ℝ ∞ a.q p)
    (h : IsUnit (fderiv ℝ a.q p)) :
    ContDiffAt ℝ ∞ (Function.invFun a.q) (a.q p) := by
  obtain ⟨u,hu⟩ := h
  let e := ContinuousLinearEquiv.ofUnit u
  have f : HasFDerivAt a.q (e : E →L[ℝ] E) p := by
    change HasFDerivAt a.q (u : E →L[ℝ] E) p
    rw [hu]
    exact (c.differentiableAt (by simp)).hasFDerivAt
  have n : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  apply (c.to_localInverse f n).congr_of_eventuallyEq
  rw [←a.emb.map_nhds_eq]
  let k := c.toPartialHomeomorph a.q f n
  have m : k.source ∈ 𝓝 p := k.open_source.mem_nhds (c.mem_toPartialHomeomorph_source f n)
  change ∀ᶠ x in 𝓝 p, Function.invFun a.q (a.q x) = k.symm (k x)
  filter_upwards [m] with x hx
  exact (Function.leftInverse_invFun a.emb.injective x).trans (k.left_inv hx).symm

theorem smooth_tile (a : Cuff.Box Ω) (g : Spine Ω f) (hr : 0 < r)
    (hq : a.q = coord f ∘ fit r) : SmoothBox a := by
  let F := coord f ∘ affine r
  have sf : ContDiff ℝ ∞ F := (smooth g.smooth).comp (affine_smooth r)
  let W := cube r ∩ {p | IsUnit (fderiv ℝ F p)}
  have op : IsOpen W :=
    (cube_open r).inter (Units.isOpen.preimage (sf.continuous_fderiv (by simp)))
  have local_eq (p : E) (hp : p ∈ W) : a.q =ᶠ[𝓝 p] F := by
    filter_upwards [op.mem_nhds hp] with x hx
    rw [hq]
    exact congrArg (coord f) (fit_cube r hx.1)
  have c (p : E) (hp : p ∈ W) : ContDiffAt ℝ ∞ a.q p :=
    sf.contDiffAt.congr_of_eventuallyEq (local_eq p hp)
  have i := Function.leftInverse_invFun a.emb.injective
  refine ⟨W,op,fun _ hp => ⟨cube_mem hr hp,unit_tile g hr hp⟩,a.emb.isOpenMap _ op,
    fun x hx => (c x hx).contDiffWithinAt,?_,fun x _ => i x,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have u : IsUnit (fderiv ℝ a.q x) := by
      rw [(local_eq x hx).fderiv_eq]
      exact hx.2
    exact (inverse_smooth a (c x hx) u).contDiffWithinAt
  · rintro _ ⟨x,_,rfl⟩
    exact congrArg a.q (i x)

end BK.Geo.Tubular
