import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
open MeasureTheory Set Filter Module
open scoped ContDiff Topology unitInterval

/-! Perturb a smooth curve in three-space while keeping the two feet.
The exceptional parameters are images of two-dimensional smooth maps.
Two scalar profiles remove the exceptional equal-profile pairs as well. -/
noncomputable section
namespace BK.Geo.Arc

abbrev E := (ℝ × ℝ) × ℝ
abbrev D := ℝ × ℝ

theorem thin {f : D → E} {s : Set D} (h : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    dimH (f '' s) ≤ 2 := by
  refine (dimH_image_le_of_locally_lipschitzOn ?_).trans
    ((dimH_mono (subset_univ s)).trans ?_)
  · intro x hx
    obtain ⟨c,t,ht,hc⟩ := ((h x hx).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).exists_lipschitzOnWith
    exact ⟨c,t,mem_nhdsWithin_of_mem_nhds ht,hc⟩
  · rw [Real.dimH_univ_eq_finrank]
    simp [D,finrank_prod,finrank_self]

def shift (f : ℝ → E) (r : ℝ → ℝ) (v : E) (t : ℝ) := f t + r t • v

def secant (f : ℝ → E) (r : ℝ → ℝ) (p : D) : E :=
  (r p.1 - r p.2)⁻¹ • (f p.2 - f p.1)

def stall (f : ℝ → E) (r : ℝ → ℝ) (p : D) : E :=
  ((deriv r p.1)⁻¹ • (-(deriv f p.1).1), p.2)

theorem choose_regular {f : ℝ → E} {r : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hr : ContDiff ℝ ∞ r) {ε : ℝ} (he : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧
    (∀ s t, shift f r v s = shift f r v t → r s = r t ∧ f s = f t) ∧
    (∀ s, (deriv (shift f r v) s).1 = 0 → deriv r s = 0 ∧ (deriv f s).1 = 0) := by
  let A : Set D := {p | r p.1 ≠ r p.2}
  let B : Set D := {p | deriv r p.1 ≠ 0}
  have ha : dimH (secant f r '' A) ≤ 2 := by
    apply thin
    intro p hp
    exact (((hr.comp contDiff_fst).sub (hr.comp contDiff_snd)).contDiffAt.inv
      (sub_ne_zero.mpr hp)).smul ((hf.comp contDiff_snd).sub (hf.comp contDiff_fst)).contDiffAt
  have hb : dimH (stall f r '' B) ≤ 2 := by
    apply thin
    intro p hp
    have h := (contDiff_infty_iff_deriv.mp hf).2
    have k := (contDiff_infty_iff_deriv.mp hr).2
    exact (((k.comp contDiff_fst).contDiffAt.inv hp).smul
      (h.fst.neg.comp contDiff_fst).contDiffAt).prodMk contDiffAt_snd
  have hd : Dense (secant f r '' A ∪ stall f r '' B)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union]
    refine (max_le ha hb).trans_lt ?_
    norm_num [E,finrank_prod,finrank_self]
  obtain ⟨v,hv,hv'⟩ := hd.exists_dist_lt 0 he
  rw [dist_zero_left] at hv'
  refine ⟨v,hv',?_,?_⟩
  · intro s t eq
    change f s + r s • v = f t + r t • v at eq
    have e : r s = r t := by
      by_contra hn
      apply hv
      refine Or.inl ⟨(s,t),hn,?_⟩
      have heq : f t - f s = (r s - r t) • v := by
        rw [sub_smul]
        rw [sub_eq_sub_iff_add_eq_add]
        exact eq.symm.trans (add_comm _ _)
      change (r s - r t)⁻¹ • (f t - f s) = v
      rw [heq,inv_smul_smul₀ (sub_ne_zero.mpr hn)]
    exact ⟨e,add_right_cancel (e ▸ eq : f s + r t • v = f t + r t • v)⟩
  · intro t h
    have hdv := (((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.add
      (((contDiff_infty_iff_deriv.mp hr).1 t).hasDerivAt.smul_const v)).deriv
    unfold shift at h
    rw [hdv,Prod.fst_add,Prod.smul_fst] at h
    have e : deriv r t = 0 := by
      by_contra hn
      apply hv
      refine Or.inr ⟨(t,v.2),hn,Prod.ext ?_ rfl⟩
      change (deriv r t)⁻¹ • (-(deriv f t).1) = v.1
      rw [← eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h),inv_smul_smul₀ hn]
    exact ⟨e,by simpa only [e,zero_smul,add_zero] using h⟩
end BK.Geo.Arc
