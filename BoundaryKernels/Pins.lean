import BoundaryKernels.Clearance

/-! Interpolation at the two inner endpoints. The endpoints on the link are
fixed separately by the factor a(t) = t(1-t). -/
noncomputable section
open Set
open scoped unitInterval ContDiff
namespace BK.Geo.Fusion
open Arc

theorem approx_free (p : C(I,E)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ ∀ t : I, dist (g t) (p t) < ε := by
  obtain ⟨k,_,_,hk⟩ := Strip.planeApprox ⟨fun t => (p t).1,p.continuous.fst⟩ he
  obtain ⟨l,_,_,hl⟩ := Strip.approximate ⟨fun t => (p t).2,p.continuous.snd⟩ he
  refine ⟨fun t => (k.atTime t,l.eval t),
    ((Strip.smooth_eval k.p).prodMk (Strip.smooth_eval k.q)).prodMk (Strip.smooth_eval l),?_⟩
  intro t
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq]
  exact ⟨hk t,hl t⟩

variable {Ω : Set E} {d : ℝ} (j : Gap Ω d) (p : Path (start j) (stop j))

lemma sr (d : ℝ) : ContDiff ℝ ∞ (ramp d) :=
  (contDiff_id.sub contDiff_const).div_const _

include j in
lemma bounds (t : I) : |ramp d t| ≤ 2 ∧ |1-ramp d t| ≤ 2 := by
  have h : -1 ≤ ramp d t ∧ ramp d t ≤ 2 := by
    rw [ramp,le_div_iff₀ (dpos j),div_le_iff₀ (dpos j)]
    constructor <;> linarith [j.pos,j.small,t.2.1,t.2.2]
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith [h.1,h.2]

theorem pins {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ → E, ContDiff ℝ ∞ k ∧ k d = 0 ∧ k (1-d) = 0 ∧
    ∀ t : I, dist (k t) (lift j p t) < ε := by
  obtain ⟨g,hg,e⟩ := approx_free ⟨lift j p,liftc j p⟩ (by linarith : 0 < ε/6)
  change ∀ t : I, dist (g t) (lift j p t) < ε/6 at e
  have z0 : ‖g d‖ < ε/6 := by
    let v : I := ⟨d,j.pos.le,by linarith [j.small]⟩
    have a := e v
    rw [liftL _ _ (show (v:ℝ) ≤ d from le_rfl),dist_zero_right] at a
    exact a
  have z1 : ‖g (1-d)‖ < ε/6 := by
    let v : I := ⟨1-d,by linarith [j.small],by linarith [j.pos]⟩
    have a := e v
    rw [liftR _ _ (show 1-d ≤ (v:ℝ) from le_rfl),dist_zero_right] at a
    exact a
  let r (t : ℝ) := (1-ramp d t) • g d + ramp d t • g (1-d)
  refine ⟨fun t => g t - r t,hg.sub
    (((contDiff_const.sub (sr d)).smul contDiff_const).add ((sr d).smul contDiff_const)),?_,?_,?_⟩
  · simp [r,ramp]
  · have h1 : ramp d (1-d) = 1 := by
      rw [ramp,div_eq_iff (dpos j).ne'];ring
    simp [r,h1]
  · intro t
    have h0 := mul_le_mul_of_nonneg_right (bounds j t).2 (norm_nonneg (g d))
    have h1 := mul_le_mul_of_nonneg_right (bounds j t).1 (norm_nonneg (g (1-d)))
    have rm : ‖r t‖ ≤ 2 * ‖g d‖ + 2 * ‖g (1-d)‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add h0 h1
    apply (dist_triangle _ (g t) _).trans_lt
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith [e t]

def q (d t : ℝ) := (t-d)*(t-(1-d))
def r (d t : ℝ) := a t * q d t

def fixed (d : ℝ) (k : ℝ → E) := k d = 0 ∧ k (1-d) = 0
def centre (k : ℝ → E) (t : ℝ) := level t (k t)
lemma sq (d : ℝ) : ContDiff ℝ ∞ (q d) :=
  (contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)
lemma rd (d : ℝ) : ContDiff ℝ ∞ (r d) := ha.mul (sq d)
lemma sc {k : ℝ → E} (h : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (centre k) :=
  sl.add (ha.smul h)

include j in
lemma qbound (t : I) : |q d t| ≤ 1 := by
  have h : |(t:ℝ)-d| ≤ 1 := abs_le.mpr (by constructor <;> linarith [j.pos,j.small,t.2.1,t.2.2])
  have g : |(t:ℝ)-(1-d)| ≤ 1 := abs_le.mpr (by constructor <;> linarith [j.pos,j.small,t.2.1,t.2.2])
  rw [q,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) g).trans h

lemma at_root {k : ℝ → E} (hk : fixed d k) {t : ℝ} (e : r d t = 0) :
    centre k t = line t := by
  rcases mul_eq_zero.mp e with h|h
  · simp [centre,level,h]
  · rcases mul_eq_zero.mp h with h|h <;> rw [sub_eq_zero.mp h] <;>
      simp [centre,level,hk.1,hk.2]

include j in
lemma simple (t : ℝ) (h : r d t = 0) : deriv (r d) t ≠ 0 := by
  have ht := hasDerivAt_id' t
  have u := ht.mul ((hasDerivAt_const t (1:ℝ)).sub ht)
  have v := (ht.sub (hasDerivAt_const t d)).mul (ht.sub (hasDerivAt_const t (1-d)))
  have dr : deriv (r d) t =
      (1*(1-t)+t*(0-1)) * ((t-d)*(t-(1-d))) + t*(1-t) * ((1-0)*(t-(1-d))+(t-d)*(1-0)) :=
    (u.mul v).deriv
  rw [dr]
  simp only [r,a,q,mul_eq_zero,sub_eq_zero] at h
  have h1 : 1-d ≠ 0 := by linarith [j.small]
  have h2 : d - (1-d) ≠ 0 := by linarith [j.small]
  have h3 : 1-d-d ≠ 0 := by linarith [j.small]
  have h4 : d ≠ 0 := j.pos.ne'
  rcases h with (e|e)|(e|e) <;> first | subst t
  all_goals simp [h1,h2,h3,h4]
  linarith [j.small]

end BK.Geo.Fusion
