import BoundaryKernels.Relative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Freeze two entire collars while leaving both the secant and tangent
perturbations available on the open middle interval. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Fusion
open Arc
variable {Ω : Set E} {d : ℝ} (j : Gap Ω d) (p : Path (start j) (stop j))

def Flat (d : ℝ) (f : ℝ → E) := ∀ t, t ≤ d ∨ 1-d ≤ t → f t = line t

lemma Flat.speed {f : ℝ → E} (h : Flat d f) (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (ht : t ≤ d ∨ 1-d ≤ t) : deriv f t = line 1 := by
  have eq (S : Set ℝ) (hs : UniqueDiffOn ℝ S) (hm : t ∈ S) (e : EqOn f line S) :
      deriv f t = line 1 := by
    have a : HasDerivAt line (line 1) t :=
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ))).prodMk (hasDerivAt_const t (0:ℝ))
    rw [← (hf.differentiable (by simp) t).derivWithin (hs t hm),
      derivWithin_congr e (h t ht),a.hasDerivWithinAt.derivWithin (hs t hm)]
  rcases ht with ht|ht
  · exact eq _ (uniqueDiffOn_Iic d) ht (fun x hx => h x (.inl hx))
  · exact eq _ (uniqueDiffOn_Ici (1-d)) ht (fun x hx => h x (.inr hx))

theorem window_cut {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ t, 0 ≤ c t ∧ c t ≤ 1) ∧
      (∀ t, c t = 0 ↔ t ≤ d ∨ 1-d ≤ t) ∧
      ∀ t : I, dist (c t • lift j p t) (lift j p t) < ε := by
  let S := {t : I | ε ≤ ‖lift j p t‖}
  have reg : IsCompact S := (isClosed_le continuous_const (liftc j p).norm).isCompact
  have mem : ∃ η : ℝ, 0 < η ∧ ∀ t ∈ S, η ≤ -(q d t) := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨t,ht,m⟩ := reg.exists_isMinOn h (((sq d).continuous.comp continuous_subtype_val).neg.continuousOn)
    have ne : lift j p t ≠ 0 := by
      intro e
      change ε ≤ ‖lift j p t‖ at ht
      rw [e,norm_zero] at ht
      exact (not_le.mpr he) ht
    have l : d < (t:ℝ) := lt_of_not_ge fun z => ne (liftL j p z)
    have r : (t:ℝ) < 1-d := lt_of_not_ge fun z => ne (liftR j p z)
    exact ⟨-q d t,neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr l) (sub_neg.mpr r)),
      fun _ hs => m hs⟩
  obtain ⟨η,hη,m⟩ := mem
  let c (t : ℝ) := Real.smoothTransition (-q d t/η)
  have b (t : ℝ) : 0 ≤ c t ∧ c t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  refine ⟨c,Real.smoothTransition.contDiff.comp ((sq d).neg.div_const _),b,?_,?_⟩
  · intro t
    unfold c
    rw [Real.smoothTransition.zero_iff_nonpos,div_le_iff₀ hη,zero_mul,
      neg_nonpos,q]
    constructor
    · intro e
      by_contra z
      have ht := not_or.mp z
      exact (not_lt.mpr e) (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge ht.1)) (sub_neg.mpr (lt_of_not_ge ht.2)))
    · rintro (l|r)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (by linarith [j.small])
      · exact mul_nonneg (by linarith [j.small]) (sub_nonneg.mpr r)
  · intro t
    by_cases h : t ∈ S
    · have e : c t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div hη).mpr (m t h))
      rw [e,one_smul,dist_self]
      exact he
    change ¬ ε ≤ ‖lift j p t‖ at h
    have e : c t • lift j p t - lift j p t = (c t - 1) • lift j p t := by rw [sub_smul,one_smul]
    rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith [(b t).1],by linarith [(b t).2]⟩)).trans_lt (lt_of_not_ge h)

end BK.Geo.Fusion
