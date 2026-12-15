import BoundaryKernels.Avoid
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Smooth local left inverses and a single positive width. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology unitInterval
namespace BK.Geo.Arc

theorem inverse1 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f) (h : deriv f t ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (f t) ∧ ∀ᶠ s in 𝓝 t, g (f s) = s := by
  have e := ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt.hasFDerivAt_equiv h
  have le : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  exact ⟨_,hf.contDiffAt.to_localInverse e le,
    (hf.contDiffAt.hasStrictFDerivAt' e le).eventually_left_inverse⟩

variable {f : ℝ → E}

theorem time {t : ℝ} (hf : ContDiff ℝ ∞ f) (ht : (deriv f t).1 ≠ 0) :
    ∃ g : D → ℝ, ContDiffAt ℝ ∞ g (f t).1 ∧ ∀ᶠ s in 𝓝 t, g (f s).1 = s := by
  have u := ((contDiff_infty_iff_deriv.mp hf.fst.fst).1 t).hasDerivAt
  have v := ((contDiff_infty_iff_deriv.mp hf.fst.snd).1 t).hasDerivAt
  have w := ((contDiff_infty_iff_deriv.mp hf.snd).1 t).hasDerivAt
  by_cases h : deriv (fun s => (f s).1.1) t = 0
  · have e : deriv (fun s => (f s).1.2) t ≠ 0 := by
      intro n
      apply ht
      have he := ((u.prodMk v).prodMk w).deriv
      change deriv f t = _ at he
      rw [he]; exact Prod.ext h n
    obtain ⟨g,hg,eg⟩ := inverse1 hf.fst.snd e
    exact ⟨g ∘ Prod.snd,hg.comp _ contDiffAt_snd,eg⟩
  · obtain ⟨g,hg,eg⟩ := inverse1 hf.fst.fst h
    exact ⟨g ∘ Prod.fst,hg.comp _ contDiffAt_fst,eg⟩

def sheet (f : ℝ → E) (x : D) : E := ((f x.1).1,(f x.1).2 + x.2)

lemma sheet_zero (t : ℝ) : sheet f (t,0) = f t := by simp [sheet]

theorem smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sheet f) :=
  (hf.fst.comp contDiff_fst).prodMk ((hf.snd.comp contDiff_fst).add contDiff_snd)

def LocalRead (F : D → E) (p : D) : Prop :=
  ∃ g : E → D, ContDiffAt ℝ ∞ g (F p) ∧ ∀ᶠ q in 𝓝 p, g (F q) = q

theorem read (hf : ContDiff ℝ ∞ f) (ht : ∀ t, (deriv f t).1 ≠ 0) (p : D) :
    LocalRead (sheet f) p := by
  obtain ⟨g,hg,eg⟩ := time hf (ht p.1)
  let u : E → ℝ := g ∘ Prod.fst
  have hu : ContDiffAt ℝ ∞ u (sheet f p) := hg.comp (sheet f p) contDiffAt_fst
  refine ⟨fun v => (u v, v.2 - (f (u v)).2),
    hu.prodMk (contDiffAt_snd.sub (hf.snd.contDiffAt.comp _ hu)),?_⟩
  have ev : ∀ᶠ q in 𝓝 p, u (sheet f q) = q.1 := (continuousAt_fst.tendsto).eventually eg
  filter_upwards [ev] with q hq
  rw [hq]
  exact Prod.ext rfl (add_sub_cancel_left _ _)

theorem nearby {F : D → E} {p : D} (h : LocalRead F p) :
    ∃ t ∈ 𝓝 p, InjOn F t := by
  obtain ⟨g,_,he⟩ := h
  exact ⟨_,he,fun x hx y hy eq =>
    (show g (F x) = x from hx).symm.trans ((congrArg g eq).trans hy)⟩
end BK.Geo.Arc
