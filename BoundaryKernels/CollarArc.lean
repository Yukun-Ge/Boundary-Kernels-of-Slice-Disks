import BoundaryKernels.CollarCut

/-! Relative smooth realization fixing two whole rays. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Fusion
open Arc
variable {Ω : Set E} {d : ℝ} (j : Gap Ω d) (p : Path (start j) (stop j))

set_option maxHeartbeats 600000
theorem relative_flat {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ → E, ContDiff ℝ ∞ k ∧ fixed d k ∧ (∀ t : I, dist (k t) (lift j p t) < ε) ∧
      Function.Injective (centre k) ∧ (∀ t : ℝ, (deriv (centre k) t).1 ≠ 0) ∧
      Flat d (centre k) := by
  have h4 : 0 < ε/4 := by linarith
  obtain ⟨c,hc,b,z,er⟩ := window_cut j p h4
  obtain ⟨g,hg,hg'⟩ := approx_free ⟨lift j p,liftc j p⟩ h4
  change ∀ t : I, dist (g t) (lift j p t) < ε/4 at hg'
  let G (t : ℝ) := c t • g t
  let P (t : ℝ) := a t * c t
  have hG : ContDiff ℝ ∞ G := hc.smul hg
  have hP : ContDiff ℝ ∞ P := ha.mul hc
  obtain ⟨u,hu,du,eu⟩ := choose_regular (sc hG) hP h4
  have hf : ContDiff ℝ ∞ (shift (centre G) P u) := (sc hG).add (hP.smul contDiff_const)
  obtain ⟨v,hv,dv,ev⟩ := choose_regular hf (contDiff_id.mul hP) h4
  let k (t : ℝ) := G t + c t • u + (t * c t) • v
  have hk : ContDiff ℝ ∞ k := (hG.add (hc.smul contDiff_const)).add
    ((contDiff_id.mul hc).smul contDiff_const)
  have e : centre k = shift (shift (centre G) P u) (fun t => t * P t) v := by
    funext t
    simp only [centre,level,k,shift,P,smul_add,← mul_smul,add_assoc]
    rw [mul_left_comm (a t) t]
  have root (t : ℝ) (ht : P t = 0) : t ≤ d ∨ 1-d ≤ t := by
    rcases mul_eq_zero.mp ht with w|w
    · rcases mul_eq_zero.mp w with w|w
      · exact .inl (w.le.trans j.pos.le)
      · right;linarith [j.pos]
    · exact (z t).mp w
  have off (t : ℝ) (ht : t ≤ d ∨ 1-d ≤ t) : k t = 0 := by simp [k,G,(z t).mpr ht]
  have flat : Flat d (centre k) := fun t ht => by simp [centre,level,off t ht]
  refine ⟨k,hk,⟨off d (.inl le_rfl),off _ (.inr le_rfl)⟩,?_,?_,?_,flat⟩
  · intro t
    have bc : |c t| ≤ 1 := by rw [abs_of_nonneg (b t).1];exact (b t).2
    have bt : |(t:ℝ)*c t| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right t.2.1 bc).trans t.2.2
    have m : dist (k t) (G t) ≤ ‖u‖ + ‖v‖ := by
      unfold k
      rw [dist_eq_norm,add_assoc,add_sub_cancel_left]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) bc)
        (mul_le_of_le_one_left (norm_nonneg _) bt)
    have n : dist (G t) (c t • lift j p t) ≤ dist (g t) (lift j p t) := by
      unfold G
      rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) bc
    apply (dist_triangle _ (G t) _).trans_lt
    linarith [hg' t,er t,dist_triangle (G t) (c t • lift j p t) (lift j p t)]
  · rw [e]
    intro s t heq
    obtain ⟨e₁,e₂⟩ := dv _ _ heq
    obtain ⟨e₃,e₄⟩ := du _ _ e₂
    change s * P s = t * P t at e₁
    rw [e₃] at e₁
    by_cases hr : P t = 0
    · have b0 : Flat d (centre G) := fun x hx => by simp [centre,level,G,(z x).mpr hx]
      rw [b0 _ (root _ (e₃.trans hr)),b0 _ (root _ hr)] at e₄
      exact congrArg (fun x : E => x.1.1) e₄
    exact mul_right_cancel₀ hr e₁
  · intro t et
    have ef := et
    rw [e] at ef
    obtain ⟨e₁,e₂⟩ := ev _ ef
    have f := (eu _ e₂).1
    have m : 1*P t + t * deriv P t = 0 :=
      ((hasDerivAt_id' t).mul (((contDiff_infty_iff_deriv.mp hP).1 t).hasDerivAt)).deriv.symm.trans e₁
    have m' : P t = 0 := by simpa only [f,mul_zero,one_mul,add_zero] using m
    rw [flat.speed (sc hk) t (root _ m')] at et
    exact one_ne_zero (congrArg Prod.fst et : (1:ℝ) = 0)

end BK.Geo.Fusion
