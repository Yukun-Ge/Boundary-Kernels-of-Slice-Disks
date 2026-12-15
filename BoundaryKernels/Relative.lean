import BoundaryKernels.Pins

/-! An embedded centre with all four marked points fixed. -/
noncomputable section
open scoped unitInterval ContDiff
namespace BK.Geo.Fusion
open Arc
variable {Ω : Set E} {d : ℝ} (j : Gap Ω d) (p : Path (start j) (stop j))

def perturb (k : ℝ → E) (d : ℝ) (u v : E) (t : ℝ) :=
  k t + q d t • u + (t * q d t) • v

theorem factor (k : ℝ → E) (d : ℝ) (u v : E) :
    centre (perturb k d u v) =
      shift (shift (centre k) (r d) u) (fun t => t * r d t) v := by
  funext t
  simp only [centre,level,perturb,shift,r,smul_add,← mul_smul,add_assoc]
  rw [mul_left_comm (a t) t]

theorem relative {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ → E, ContDiff ℝ ∞ k ∧ fixed d k ∧ (∀ t : I, dist (k t) (lift j p t) < ε) ∧
      Function.Injective (centre k) ∧ ∀ t : ℝ, (deriv (centre k) t).1 ≠ 0 := by
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨g,hg,h0,h1,hg'⟩ := pins j p h3
  obtain ⟨u,hu,du,eu⟩ := choose_regular (sc hg) (rd d) h3
  have hf : ContDiff ℝ ∞ (shift (centre g) (r d) u) := (sc hg).add ((rd d).smul contDiff_const)
  obtain ⟨v,hv,dv,ev⟩ := choose_regular hf (contDiff_id.mul (rd d)) h3
  refine ⟨perturb g d u v,(hg.add ((sq d).smul contDiff_const)).add
    ((contDiff_id.mul (sq d)).smul contDiff_const),?_,?_,?_,?_⟩
  · simp [fixed,perturb,q,h0,h1]
  · intro t
    have e : |(t:ℝ)*q d t| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right t.2.1 (qbound j t)).trans t.2.2
    have m : dist (perturb g d u v t) (g t) ≤ ‖u‖ + ‖v‖ := by
      rw [perturb,dist_eq_norm,add_assoc,add_sub_cancel_left]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (qbound j t))
        (mul_le_of_le_one_left (norm_nonneg _) e)
    apply (dist_triangle _ (g t) _).trans_lt
    linarith [hg' t]
  · rw [factor]
    intro s t e
    obtain ⟨e₁,e₂⟩ := dv _ _ e
    obtain ⟨e₃,e₄⟩ := du _ _ e₂
    change s * r d s = t * r d t at e₁
    rw [e₃] at e₁
    by_cases hr : r d t = 0
    · have fixedg : fixed d g := ⟨h0,h1⟩
      rw [at_root fixedg (e₃.trans hr),at_root fixedg hr] at e₄
      exact congrArg (fun x : E => x.1.1) e₄
    exact mul_right_cancel₀ hr e₁
  · rw [factor]
    intro t e
    obtain ⟨e₁,e₂⟩ := ev _ e
    have f := (eu _ e₂).1
    have a : 1*r d t + t * deriv (r d) t = 0 :=
      ((hasDerivAt_id' t).mul (((contDiff_infty_iff_deriv.mp (rd d)).1 t).hasDerivAt)).deriv.symm.trans e₁
    exact simple j t (by simpa only [f,mul_zero,one_mul,add_zero] using a) f

end BK.Geo.Fusion
