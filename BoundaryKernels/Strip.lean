import BoundaryKernels.Paths
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
A smooth strip for a word in a product chart Ω × I.
Approximate each horizontal coordinate by a polynomial with its endpoints
fixed. Use height itself as the parameter. A smooth left inverse on all of
three-space rules out self-intersections, even after thickening.
-/
noncomputable section
open scoped unitInterval ContDiff
open Polynomial
namespace BK.Geo.Strip

theorem approximate (f : C(I,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ[X], p.eval 0 = f 0 ∧ p.eval 1 = f 1 ∧ ∀ t : I, |p.eval (t : ℝ) - f t| < ε := by
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨q,hq⟩ := exists_polynomial_near_continuousMap 0 1 f _ hp
  have e (t : I) : |q.eval (t : ℝ) - f t| < ε / 3 :=
    (ContinuousMap.norm_lt_iff _ hp).mp hq t
  let a := f 0 - q.eval 0
  let b := f 1 - q.eval 1
  have ha : |a| < ε / 3 := by
    unfold a
    rw [abs_sub_comm]
    exact e 0
  have hb : |b| < ε / 3 := by
    unfold b
    rw [abs_sub_comm]
    exact e 1
  refine ⟨q + (1 - X) * C a + X * C b, ?_, ?_, ?_⟩
  · simp [a]
  · simp [b]
  · intro t
    rw [eval_add,eval_add,eval_mul,eval_mul,eval_sub,eval_one,eval_X,eval_C,eval_C]
    have h₁ : |(1 - (t : ℝ)) * a| < ε / 3 := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ t.2.1)) ha
    have h₂ : |(t : ℝ) * b| < ε / 3 := by
      rw [abs_mul,abs_of_nonneg t.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) t.2.2) hb
    rw [add_sub_right_comm,add_sub_right_comm]
    exact lt_of_le_of_lt (le_trans (abs_add_le _ _)
      (add_le_add_right (abs_add_le _ _) _)) (lt_of_lt_of_eq
        (add_lt_add (add_lt_add (e t) h₁) h₂) (by ring))

abbrev Plane := ℝ × ℝ

structure Curve where
  p : ℝ[X]
  q : ℝ[X]

def Curve.atTime (c : Curve) (t : ℝ) : Plane := (c.p.eval t,c.q.eval t)
def Curve.sheet (c : Curve) (v : Plane) : Plane × ℝ :=
  ((c.p.eval v.1 + v.2, c.q.eval v.1),v.1)
def Curve.read (c : Curve) (v : Plane × ℝ) : Plane := (v.2, v.1.1 - c.p.eval v.2)

theorem smooth_eval (p : ℝ[X]) : ContDiff ℝ ∞ (fun t : ℝ => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)

theorem Curve.regular (c : Curve) :
    ContDiff ℝ ∞ c.sheet ∧ ContDiff ℝ ∞ c.read ∧
    Function.LeftInverse c.read c.sheet ∧ Topology.IsEmbedding c.sheet := by
  have f : ContDiff ℝ ∞ c.sheet := by
    exact (((smooth_eval c.p).comp contDiff_fst |>.add contDiff_snd).prodMk
      ((smooth_eval c.q).comp contDiff_fst)).prodMk contDiff_fst
  have g : ContDiff ℝ ∞ c.read :=
    contDiff_snd.prodMk ((contDiff_fst.comp contDiff_fst).sub
      ((smooth_eval c.p).comp contDiff_snd))
  have h : Function.LeftInverse c.read c.sheet := by
    rintro ⟨a,b⟩
    simp [sheet, read]
  exact ⟨f,g,h,h.isEmbedding g.continuous f.continuous⟩

theorem planeApprox (f : C(I,Plane)) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Curve, c.atTime 0 = f 0 ∧ c.atTime 1 = f 1 ∧
      ∀ t : I, dist (c.atTime t) (f t) < ε := by
  obtain ⟨p,hp,kp,ep⟩ := approximate (⟨fun t => (f t).1, f.continuous.fst⟩) he
  obtain ⟨q,hq,kq,eq⟩ := approximate (⟨fun t => (f t).2, f.continuous.snd⟩) he
  refine ⟨⟨p,q⟩, Prod.ext hp hq,Prod.ext kp kq,fun t => ?_⟩
  rw [Prod.dist_eq, max_lt_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨ep t,eq t⟩

variable {Ω : Set Plane}

theorem width (hΩ : IsOpen Ω) (c : Curve) (hc : ∀ t : I, c.atTime t ∈ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : I) (s : ℝ), |s| ≤ ε → (c.sheet (t,s)).1 ∈ Ω := by
  have h : Continuous fun t : I => c.atTime t :=
    (((smooth_eval c.p).continuous.prodMk (smooth_eval c.q).continuous).comp continuous_subtype_val)
  obtain ⟨δ,hδ,hd⟩ := (isCompact_range h).exists_thickening_subset_open hΩ
    (Set.range_subset_iff.mpr hc)
  refine ⟨δ/2, half_pos hδ,fun t s hs => hd (Metric.mem_thickening_iff.mpr
    ⟨c.atTime t,⟨t,rfl⟩,?_⟩)⟩
  simp only [Curve.sheet,Curve.atTime,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,add_sub_cancel_left]
  exact ⟨lt_of_le_of_lt hs (half_lt_self hδ),hδ⟩


def blend (s a b : I) : I :=
  ⟨σ s * (a : ℝ) + (s : ℝ) * (b : ℝ),
    show (σ s : ℝ) • (a : ℝ) + (s : ℝ) • (b : ℝ) ∈ I from
      convex_Icc _ _ a.2 b.2 (σ s).2.1 s.2.1 (by simp)⟩

@[simp] theorem blend0 (a b : I) : blend 0 a b = a := by
  apply Subtype.ext
  simp [blend]

@[simp] theorem blend1 (a b : I) : blend 1 a b = b := by
  apply Subtype.ext
  simp [blend]

@[simp] theorem blend_same (s a : I) : blend s a a = a := by
  apply Subtype.ext
  simp [blend]
  ring

def mix (s : I) (u v : Plane) := u + (s : ℝ) • (v - u)

@[simp] theorem mix0 (a b : Plane) : mix 0 a b = a := by simp [mix]
@[simp] theorem mix1 (a b : Plane) : mix 1 a b = b := by simp [mix]
@[simp] theorem mix_same (s : I) (a : Plane) : mix s a a = a := by simp [mix]

theorem inside (hΩ : IsOpen Ω) (f : C(I,Plane)) (hf : ∀ t, f t ∈ Ω) :
    ∃ c : Curve, c.atTime 0 = f 0 ∧ c.atTime 1 = f 1 ∧
      ∀ s t : I, mix s (f t) (c.atTime t) ∈ Ω := by
  obtain ⟨ε,he,h⟩ := (isCompact_range f.continuous).exists_thickening_subset_open hΩ
    (Set.range_subset_iff.mpr hf)
  obtain ⟨c,h0,h1,hc⟩ := planeApprox f he
  refine ⟨c,h0,h1,fun s t => h (Metric.mem_thickening_iff.mpr ⟨f t,⟨t,rfl⟩,?_⟩)⟩
  rw [mix,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.2.2)
    (by rw [← dist_eq_norm]; exact hc t)

def coords (p : Ω × I) : Plane × ℝ := (p.1.val,p.2)

theorem coords_inj : Function.Injective (coords (Ω := Ω)) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

variable {a b : Ω}

def sheetPath (c : Curve) (h₀ : c.atTime 0 = a.val) (h₁ : c.atTime 1 = b.val)
    (h : ∀ t : I, c.atTime t ∈ Ω) : Path (a,(0 : I)) (b,(1 : I)) where
  toFun t := (⟨c.atTime t, h t⟩, t)
  source' := Prod.ext (Subtype.ext h₀) rfl
  target' := Prod.ext (Subtype.ext h₁) rfl
  continuous_toFun :=
    ((((smooth_eval c.p).continuous.prodMk (smooth_eval c.q).continuous).comp
      continuous_subtype_val).subtype_mk _).prodMk continuous_id

theorem graph (hΩ : IsOpen Ω) (γ : Path (a,(0 : I)) (b,(1 : I))) :
    ∃ (p : Path (a,(0 : I)) (b,(1 : I))) (c : Curve),
      γ.Homotopic p ∧ (∀ t : I, coords (p t) = c.sheet (t,0)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (t : I) (s : ℝ), |s| ≤ ε → (c.sheet (t,s)).1 ∈ Ω := by
  let f : C(I,Plane) := ⟨fun t => (γ t).1.val, continuous_subtype_val.comp γ.continuous.fst⟩
  obtain ⟨c,h₀,h₁,h⟩ := inside hΩ f (fun t => (γ t).1.property)
  have h0 : c.atTime 0 = a.val := h₀.trans (congrArg (fun p : Ω × I => p.1.val) γ.source)
  have h1 : c.atTime 1 = b.val := h₁.trans (congrArg (fun p : Ω × I => p.1.val) γ.target)
  have hc (t : I) : c.atTime t ∈ Ω := by simpa only [mix1] using h 1 t
  let p := sheetPath c h0 h1 hc
  refine ⟨p,c,?_,?_,width hΩ c hc⟩
  · have cg : Continuous (fun t : I => c.atTime t) :=
      ((smooth_eval c.p).continuous.prodMk (smooth_eval c.q).continuous).comp continuous_subtype_val
    refine ⟨{
      toFun := fun st => (⟨mix st.1 (f st.2) (c.atTime st.2), h st.1 st.2⟩,
        blend st.1 (γ st.2).2 st.2)
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact (f.continuous.comp continuous_snd).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((cg.comp continuous_snd).sub (f.continuous.comp continuous_snd)))
      · unfold blend
        fun_prop
    · intro t
      exact Prod.ext (Subtype.ext (mix0 _ _)) (blend0 _ _)
    · intro t
      exact Prod.ext (Subtype.ext (mix1 _ _)) (blend1 _ _)
    · intro s t ht
      apply Prod.ext
      · apply Subtype.ext
        change mix s (f t) (c.atTime t) = f t
        rcases ht with ht|ht
        · subst t; exact h₀ ▸ mix_same s (f 0)
        · change t = 1 at ht
          subst t; exact h₁ ▸ mix_same s (f 1)
      · change blend s (γ t).2 t = (γ t).2
        rcases ht with ht|ht
        · subst t; rw [γ.source]; exact blend_same _ _
        · change t = 1 at ht
          subst t; rw [γ.target]; exact blend_same _ _
  · intro t
    change (c.atTime t,(t : ℝ)) = c.sheet (t,0)
    simp only [Curve.atTime, Curve.sheet,add_zero]


/-- A parametrized strip with a globally smooth left inverse in the chart.
The parameter interval in the second coordinate is symmetric about the core. -/
def HasStrip (p : Path (a,(0 : I)) (b,(1 : I))) : Prop :=
  ∃ (c : Curve) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ c.sheet ∧ ContDiff ℝ ∞ c.read ∧
    Function.LeftInverse c.read c.sheet ∧ Topology.IsEmbedding c.sheet ∧
    (∀ t : I, coords (p t) = c.sheet (t,0)) ∧
    ∀ (t : I) (s : ℝ), |s| ≤ ε → (c.sheet (t,s)).1 ∈ Ω

theorem prescribed_strip (hΩ : IsOpen Ω) {o : Ω × I}
    (A : Path o (a,(0 : I))) (B : Path o (b,(1 : I))) (w : Pi1 o) :
    ∃ p : Path (a,(0 : I)) (b,(1 : I)), HasStrip p ∧
      loop ((A.trans p).trans B.symm) = w := by
  obtain ⟨γ,hγ⟩ := prescribe A B w
  obtain ⟨p,c,hp,hc,ε,hε,hs⟩ := graph hΩ γ
  obtain ⟨hf,hg,hl,he⟩ := c.regular
  refine ⟨p,⟨c,ε,hε,hf,hg,hl,he,hc,hs⟩,?_⟩
  have e : route γ = route p := Quotient.sound hp
  change route _ = _ at hγ ⊢
  simp only [route_trans] at hγ ⊢
  rwa [← e]

end BK.Geo.Strip

