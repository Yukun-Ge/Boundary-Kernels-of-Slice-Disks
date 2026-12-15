import BoundaryKernels.SkinExample
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Example
open Round
def shear (f : C(ℝ,ℝ)) : E ≃ₜ E where
  toFun p := ((p.1.1+f p.2,p.1.2),p.2)
  invFun p := ((p.1.1-f p.2,p.1.2),p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma graph (a : E ≃ₜ E) (ha : ContDiff ℝ ∞ a) (hi : ContDiff ℝ ∞ a.symm)
    (x : E) (f : C(ℝ,ℝ)) (s : ∀ᶠ z in 𝓝 x.2, ContDiffAt ℝ ∞ f z)
    (j : ∀ᶠ p in 𝓝 x, a p ∉ openSet ↔ p.1.2 = 0 ∧ p.1.1 = f p.2) :
    StraightAt openSet (a x) := by
  let q := (shear f).trans a
  let y := (shear f).symm x
  have z : shear f y = x := (shear f).apply_symm_apply _
  refine ⟨q,y,⟨q.isOpenEmbedding,?_⟩,congrArg a z,?_⟩
  · have e : invFun q = q.symm := by
      funext p
      obtain ⟨r,rfl⟩ := q.surjective p
      rw [leftInverse_invFun q.injective,q.symm_apply_apply]
    rw [e]
    have c : ContinuousAt Prod.snd y := continuousAt_snd
    filter_upwards [c.eventually s] with p v
    have fwd : ContDiffAt ℝ ∞ (shear f) p :=
      ((contDiffAt_fst.fst.add (v.comp _ contDiffAt_snd)).prodMk contDiffAt_fst.snd).prodMk
        contDiffAt_snd
    have back : ContDiffAt ℝ ∞ (shear f).symm (shear f p) :=
      ((contDiffAt_fst.fst.sub (v.comp (shear f p) contDiffAt_snd)).prodMk
        contDiffAt_fst.snd).prodMk contDiffAt_snd
    refine ⟨ha.contDiffAt.comp _ fwd,?_⟩
    have b : ContDiffAt ℝ ∞ (shear f).symm (a.symm (q p)) := by
      change ContDiffAt ℝ ∞ (shear f).symm (a.symm (a (shear f p)))
      rwa [a.symm_apply_apply]
    exact b.comp _ hi.contDiffAt
  have b : ContinuousAt (shear f) y := (shear f).continuous.continuousAt
  rw [←z] at j
  filter_upwards [b.eventually j] with p k
  change a (shear f p) ∉ openSet ↔ _
  rw [k]
  simp [shear]

lemma chart (a : E ≃ₜ E) (ha : ContDiff ℝ ∞ a) (hi : ContDiff ℝ ∞ a.symm)
    (x : E) (u : ℝ) (f : ℝ → ℝ) (s : ContDiff ℝ ∞ f)
    (n : x.1.1+u ≠ 0) (e : (x.1.1+u)^2 = f x.2)
    (j : ∀ᶠ p in 𝓝 x, a p ∉ openSet ↔ p.1.2 = 0 ∧ (p.1.1+u)^2 = f p.2) :
    StraightAt openSet (a x) := by
  let g : C(ℝ,ℝ) := ⟨fun z => (if 0 < x.1.1+u then (1:ℝ) else -1)*Real.sqrt (f z)-u,
    (continuous_const.mul (Real.continuous_sqrt.comp s.continuous)).sub continuous_const⟩
  have l : 0 < f x.2 := e ▸ sq_pos_of_ne_zero n
  have z : ∀ᶠ v in 𝓝 x.2, 0 < f v := s.continuous.continuousAt.eventually (lt_mem_nhds l)
  refine graph a ha hi x g ?_ ?_
  · filter_upwards [z] with y k
    exact (contDiffAt_const.mul (s.contDiffAt.sqrt k.ne')).sub contDiffAt_const
  have t : ContinuousAt (fun p : E => p.1.1+u) x := by fun_prop
  have h : ∀ᶠ p in 𝓝 x, (0 < x.1.1+u ↔ 0 < p.1.1+u) := by
    rcases lt_or_gt_of_ne n with k|k
    · filter_upwards [t.eventually (gt_mem_nhds k)] with p v
      exact iff_of_false (not_lt.mpr k.le) (not_lt.mpr (le_of_lt v))
    filter_upwards [t.eventually (lt_mem_nhds k)] with p v
    exact iff_of_true k v
  filter_upwards [h,j,continuousAt_snd.eventually z] with p k m l'
  rw [m]
  apply and_congr_right
  intro _
  change (p.1.1+u)^2 = f p.2 ↔
    p.1.1 = (if 0 < x.1.1+u then (1:ℝ) else -1)*Real.sqrt (f p.2)-u
  constructor
  · intro e'
    rw [←e',Real.sqrt_sq_eq_abs]
    split_ifs with v
    · rw [abs_of_pos (k.mp v)];ring
    rw [abs_of_nonpos (not_lt.mp (mt k.mpr v))];ring
  intro e'
  rw [e',sub_add_cancel,mul_pow,Real.sq_sqrt l'.le]
  split_ifs <;> ring
end Example

end BK.Geo.Skin
