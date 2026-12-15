import BoundaryKernels.Secant

/-! The endpoint-fixing profiles separate any pair except {0,1}.
Their derivatives never vanish simultaneously. -/
noncomputable section
open scoped ContDiff unitInterval
namespace BK.Geo.Arc

def a (t : ℝ) := t * (1 - t)
def b (t : ℝ) := t * a t

lemma ha : ContDiff ℝ ∞ a := contDiff_id.mul (contDiff_const.sub contDiff_id)
lemma hb : ContDiff ℝ ∞ b := contDiff_id.mul ha

theorem profiles {s t : ℝ} (hs : a s = a t) (ht : b s = b t) (hne : s ≠ t) :
    (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h : (s-t) * a t = 0 := by rw [sub_mul,← hs];unfold b at ht;rw [←hs] at ht; exact sub_eq_zero.mpr ht
  have ht0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hs0 := hs.trans ht0
  simp only [a,mul_eq_zero,sub_eq_zero] at ht0 hs0
  rcases hs0 with e|e <;> rcases ht0 with f|f
  · exact (hne (e.trans f.symm)).elim
  · exact Or.inl ⟨e,f.symm⟩
  · exact Or.inr ⟨e.symm,f⟩
  · exact (hne (e.symm.trans f)).elim

theorem transverse (t : ℝ) (h₁ : deriv a t = 0) (h₂ : deriv b t = 0) : False := by
  have h := ((hasDerivAt_id' t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)))
  have e : 1 * (1 - t) + t * (0-1) = 0 := h.deriv.symm.trans h₁
  have f : 1 * a t + t * deriv a t = 0 :=
    ((hasDerivAt_id' t).mul (((contDiff_infty_iff_deriv.mp ha).1 t).hasDerivAt)).deriv.symm.trans h₂
  rw [h₁, show t = (1:ℝ)/2 by linarith] at f
  norm_num [a] at f

theorem approx {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hne : f 0 ≠ f 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧
      Function.Injective g ∧ (∀ t : ℝ, (deriv g t).1 ≠ 0) ∧
      ∀ t : I, dist (g t) (f t) < ε := by
  obtain ⟨u,hu,du,eu⟩ := choose_regular hf ha (half_pos he)
  let k := shift f a u
  have hk : ContDiff ℝ ∞ k := hf.add (ha.smul contDiff_const)
  obtain ⟨v,hv,dv,ev⟩ := choose_regular hk hb (half_pos he)
  refine ⟨shift k b v,hk.add (hb.smul contDiff_const),?_,?_,?_,?_,?_⟩
  · simp [k,shift,b,a]
  · simp [k,shift,b,a]
  · intro s t hst
    obtain ⟨p,q⟩ := dv s t hst
    obtain ⟨r,l⟩ := du s t q
    by_contra hn
    rcases profiles r p hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hne l
    · exact hne l.symm
  · intro t ht
    obtain ⟨p,q⟩ := ev t ht
    exact transverse t (eu t q).1 p
  · intro t
    have A : |a t| ≤ 1 := by
      rw [a,abs_mul,abs_of_nonneg t.2.1,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      exact (mul_le_of_le_one_right t.2.1 (sub_le_self _ t.2.1)).trans t.2.2
    have B : |b t| ≤ 1 := by
      rw [b,abs_mul,abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right t.2.1 A).trans t.2.2
    refine (dist_triangle _ (k t) _).trans_lt ?_
    have lim (g : ℝ → E) (r : ℝ → ℝ) (w : E) (e : |r t| ≤ 1) :
        dist (shift g r w t) (g t) ≤ ‖w‖ := by
      rw [shift,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) e
    exact (add_lt_add ((lim _ _ v B).trans_lt hv) ((lim f a u A).trans_lt hu)).trans_eq
      (add_halves ε)

end BK.Geo.Arc
