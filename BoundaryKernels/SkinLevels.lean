import BoundaryKernels.SkinRank

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


open Split Round
def clip (t : ℝ) : I := projIcc 0 1 zero_le_one t
lemma clip_u (t : ℝ) : u (clip t) = u t := by
  by_cases e : t ≤ 0
  · have j : clip t = 0 := projIcc_of_le_left zero_le_one e
    rw [j,flat₀ (t:=t) (by linarith),flat₀ (by norm_num)]
  by_cases a : 1 ≤ t
  · have j : clip t = 1 := projIcc_of_right_le zero_le_one a
    rw [j,flat₁ (t:=t) (by linarith),flat₁ (by norm_num)]
  have v : t ∈ Icc (0:ℝ) 1 := ⟨(not_le.mp e).le,(not_le.mp a).le⟩
  rw [clip,projIcc_of_mem zero_le_one v]

lemma f_clip (c : Size) (i : Bool) (v : D) (t : ℝ) : F c i (v,clip t) = F c i (v,t) := by
  simp only [F,eqn,addTop,handle,clip_u]

variable {S : Set W} {A : Set Round.P}
    (v : ∀ x t, (x,t) ∈ S ↔ (x,clip t) ∉ A) {x : E} {t : ℝ}
include v

lemma straight (c : ProductAt A x) : RegularAt S (x,t) := by
  obtain ⟨q,p,k,rfl,j⟩ := c
  let f := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
  refine via_chart k t f.contDiff ?_ ?_
  · rw [f.hasFDerivAt.fderiv]
    intro l
    exact one_ne_zero (show (1:ℝ) = 0 from DFunLike.congr_fun l ((1,0),0))
  filter_upwards [j] with r a
  intro z
  exact (v _ z).trans (a _)

lemma dynamic {c : Size} {i : Bool} {q : E → E} {p : E}
    (a : ModelAt A x c i q p) (w : (x,t) ∈ S) : RegularAt S (x,t) := by
  obtain ⟨k,rfl,_,j⟩ := a
  have e : ∀ᶠ r in 𝓝 p, ∀ z : ℝ,
      (q r,z) ∈ S ↔ r.1.2 = 0 ∧ F c i (plane r,z) = 0 := by
    filter_upwards [j] with r b
    intro z
    rw [v,b,f_clip]
  exact via_chart k t (smooth c i)
    (regular c i _ ((e.self_of_nhds t).mp w).2) e

lemma fixed {c : Size} (a : StaticAt A x c) (w : (x,t) ∈ S) : RegularAt S (x,t) := by
  obtain ⟨p,k,rfl,j,s,d⟩ := a
  let g := ContinuousLinearMap.fst ℝ D ℝ
  let f : D → ℝ := fun y => F c true (y,1)
  have b := d (plane p) ((j.self_of_nhds _).mp ((v _ _).mp w)).2
  refine via_chart k t (s.comp g.contDiff) ?_ ?_
  · intro l
    rw [fderiv_comp _ (s.differentiable (by simp) _) (g.differentiableAt),
      g.hasFDerivAt.fderiv] at l
    exact b (ContinuousLinearMap.ext fun u => DFunLike.congr_fun l (u,0))
  filter_upwards [j] with r a
  intro z
  exact (v _ z).trans (a _)

end BK.Geo.Skin
