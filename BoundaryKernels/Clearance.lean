import BoundaryKernels.FeetLine

/-! Weighted error control remains valid right up to both short edges.
Uniform ordinary distance from a compact arc to the link would be zero. -/
noncomputable section
open Filter Set
open scoped Topology unitInterval
namespace BK.Geo.Fusion
open Arc

def point (t : ℝ) (v : E) (z : ℝ) : E :=
  ((level t v).1, (level t v).2+z)

lemma base (t : ℝ) (v : E) : point t v 0 = level t v := by simp [point]

def InteriorTime (t : I) := 0 < (t:ℝ) ∧ (t:ℝ) < 1

theorem check {t : I} {v : E} (h : |v.1.1| < 1) (z : ℝ) (i : InteriorTime t) :
    (point t v z).1 ≠ (line 0).1 ∧ (point t v z).1 ≠ (line 1).1 := by
  have ht := i.1
  have ht' := i.2
  have hm : 0 < a t := mul_pos ht (by linarith)
  have el := mul_lt_mul_of_pos_left (abs_lt.mp h).1 hm
  have er := mul_lt_mul_of_pos_left (abs_lt.mp h).2 hm
  have x : (point t v z).1.1 = t + a t * v.1.1 := rfl
  constructor <;> intro e <;> rw [e] at x
  · change (0:ℝ) = t + a t * v.1.1 at x
    unfold a at *
    nlinarith
  · change (1:ℝ) = t + a t * v.1.1 at x
    unfold a at *
    nlinarith [sq_nonneg (1-(t:ℝ))]

variable {Ω : Set E} {d : ℝ} (h : Straight Ω) (j : Gap Ω d)
  (p : Path (start j) (stop j))

include h in
theorem clearance :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : I) (v : E) (z : ℝ), dist v (lift j p t) < ε → |z| < ε →
      (point t v z ∈ Ω ↔ InteriorTime t) := by
  let v : I × E × ℝ → E := fun u => lift j p u.1 + u.2.1
  let F : I × E × ℝ → E := fun u => point u.1 (v u) u.2.2
  have cv : Continuous v := ((liftc j p).comp continuous_fst).add continuous_snd.fst
  have cl : Continuous (fun u : I × E × ℝ => level u.1 (v u)) :=
    (sl.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
      ((ha.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul cv)
  have cf : Continuous F := cl.fst.prodMk (cl.snd.add continuous_snd.snd)
  have ec (t : I) : F (t,0) = level t (lift j p t) := by
    change point t (lift j p t + 0) 0 = _
    rw [add_zero,base]
  have ce : ∀ u : I × E × ℝ, u.1 = 0 → (F u).1 = (line 0).1 := by
    intro u hu
    simp [F,hu,point,level,a]
  have de : ∀ u : I × E × ℝ, u.1 = 1 → (F u).1 = (line 1).1 := by
    intro u hu
    simp [F,hu,point,level,a]
  let T := {u : I × E × ℝ | F u ∈ Ω ↔ InteriorTime u.1}
  have seam (t : I) (z : ℝ) (hv : lift j p t = 0)
      (H : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), F u ∈ Ω ↔ (F u).1 ≠ (line z).1)
      (other : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), ¬ InteriorTime u.1 → (F u).1 = (line z).1)
      (hz : z = 0 ∨ z = 1) : (t,(0:E × ℝ)) ∈ interior T := by
    rw [mem_interior_iff_mem_nhds]
    have sm : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), |(v u).1.1| < 1 :=
      cv.fst.fst.abs.continuousAt.eventually (gt_mem_nhds (by simp [v,hv]))
    change ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), F u ∈ Ω ↔ InteriorTime u.1
    filter_upwards [H,other,sm] with u hu he hq
    rw [hu]
    constructor
    · exact fun hn => by_contra (fun h => hn (he h))
    · intro hi
      have y := check hq u.2.2 hi
      rcases hz with rfl|rfl
      · exact y.1
      · exact y.2
  have sub : (univ : Set I) ×ˢ ({0} : Set (E × ℝ)) ⊆ interior T := by
    rintro ⟨t,b⟩ ⟨_,hb⟩
    change b = 0 at hb
    subst b
    rcases t.2.1.eq_or_lt with l|l
    · have e : F (t,0) = line 0 := by rw [ec];simp [level,←l,a]
      refine seam t 0 (liftL j p (l.symm.le.trans j.pos.le)) ?_ ?_ (Or.inl rfl)
      · exact cf.continuousAt.eventually (show ∀ᶠ x in 𝓝 (F (t,0)), x ∈ Ω ↔ x.1 ≠ (line 0).1 by rw [e]; exact h.left)
      · have g : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), (u.1:ℝ) < 1 :=
          (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
            (gt_mem_nhds (show (t:ℝ) < 1 by linarith))
        filter_upwards [g] with u hu hn
        exact ce u (Subtype.ext (le_antisymm (le_of_not_gt fun r => hn ⟨r,hu⟩) u.1.2.1))
    rcases t.2.2.eq_or_lt with r|r
    · have e : F (t,0) = line 1 := by rw [ec];simp [level,r,a]
      refine seam t 1 (liftR j p (by linarith [j.pos])) ?_ ?_ (Or.inr rfl)
      · exact cf.continuousAt.eventually (show ∀ᶠ x in 𝓝 (F (t,0)), x ∈ Ω ↔ x.1 ≠ (line 1).1 by rw [e]; exact h.right)
      · have g : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), 0 < (u.1:ℝ) :=
          (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (lt_mem_nhds l)
        filter_upwards [g] with u hu hn
        exact de u (Subtype.ext (le_antisymm u.1.2.2 (le_of_not_gt fun s => hn ⟨hu,s⟩)))
    · rw [mem_interior_iff_mem_nhds]
      have inside : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), F u ∈ Ω :=
        cf.continuousAt (h.interior.mem_nhds ((ec t).symm ▸ avoids j p t l r))
      have bound : ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), InteriorTime u.1 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt (Ioo_mem_nhds l r)
      change ∀ᶠ u in 𝓝 (t,(0:E × ℝ)), F u ∈ Ω ↔ InteriorTime u.1
      filter_upwards [inside,bound] with u hu hb
      exact iff_of_true hu hb
  obtain ⟨_,_,_,ho,hu,hz,hs⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior sub
  obtain ⟨ε,he,he'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hz (mem_singleton _)))
  refine ⟨ε,he,fun t y z hy hh => ?_⟩
  have u : (y-lift j p t,z) ∈ Metric.ball (0:E × ℝ) ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist (y-lift j p t) 0) (dist z 0) < ε
    rw [max_lt_iff,dist_zero_right,← dist_eq_norm,Real.dist_eq,sub_zero]
    exact ⟨hy,hh⟩
  have a : (t,y-lift j p t,z) ∈ T := interior_subset (hs ⟨hu (mem_univ t),he' u⟩)
  change point t (lift j p t + (y - lift j p t)) z ∈ Ω ↔ InteriorTime t at a
  rwa [add_sub_cancel] at a
end BK.Geo.Fusion
