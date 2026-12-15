import BoundaryKernels.Width
import BoundaryKernels.Strip

/-! No product chart or graph parametrization is assumed. The two feet must
be distinct points of the open complement. Attachment across deleted tubes
is a further operation, distinct from this relative embedding theorem. -/
noncomputable section
open scoped ContDiff Topology unitInterval
open Set
namespace BK.Geo.Arc

theorem approximate (p : C(I,E)) (hn : p 0 ≠ p 1) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ g 0 = p 0 ∧ g 1 = p 1 ∧
      Function.Injective g ∧ (∀ t : ℝ, (deriv g t).1 ≠ 0) ∧
      ∀ t : I, dist (g t) (p t) < ε := by
  obtain ⟨k,h0,h1,hk⟩ := Strip.planeApprox
    ⟨fun t => (p t).1,p.continuous.fst⟩ (half_pos he)
  obtain ⟨l,u0,u1,hl⟩ := Strip.approximate
    ⟨fun t => (p t).2,p.continuous.snd⟩ (half_pos he)
  let f : ℝ → E := fun t => (k.atTime t,l.eval t)
  have hf : ContDiff ℝ ∞ f :=
    ((Strip.smooth_eval k.p).prodMk (Strip.smooth_eval k.q)).prodMk (Strip.smooth_eval l)
  have e0 : f 0 = p 0 := Prod.ext h0 u0
  have e1 : f 1 = p 1 := Prod.ext h1 u1
  obtain ⟨g,hg,g0,g1,gj,gt,gv⟩ := approx hf (by rw [e0,e1];exact hn) (half_pos he)
  refine ⟨g,hg,g0.trans e0,g1.trans e1,gj,gt,fun t => ?_⟩
  have near : dist (f t) (p t) < ε/2 := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq]
    exact ⟨hk t,hl t⟩
  exact (dist_triangle _ (f t) _).trans_lt ((add_lt_add (gv t) near).trans_eq (add_halves ε))

variable {Ω : Set E} {x y o : Ω}

def Band (p : Path x y) : Prop :=
  ∃ (F : D → E) (w : ℝ), 0 < w ∧ ContDiff ℝ ∞ F ∧ (∀ z, LocalRead F z) ∧
    MapsTo F (rect w) Ω ∧ (Topology.IsEmbedding fun z : rect w => F z) ∧
    ∀ t : I, F (t,0) = (p t).val

theorem embedded (ho : IsOpen Ω) (hxy : x ≠ y) (p : Path x y) :
    ∃ q : Path x y, p.Homotopic q ∧ Band q := by
  let f : C(I,E) := ⟨fun t => (p t).val,continuous_subtype_val.comp p.continuous⟩
  have h0 : f 0 = x.val := congrArg Subtype.val p.source
  have h1 : f 1 = y.val := congrArg Subtype.val p.target
  obtain ⟨ε,he,hε⟩ := (isCompact_range f.continuous).exists_thickening_subset_open ho
    (range_subset_iff.mpr (fun t => (p t).property))
  obtain ⟨g,hg,g0,g1,gj,gt,hv⟩ :=
    approximate f (by rw [h0,h1]; exact fun e => hxy (Subtype.ext e)) he
  let H : I × I → E := fun u => f u.2 + (u.1:ℝ) • (g u.2 - f u.2)
  have hc : Continuous H := (f.continuous.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((hg.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
        (f.continuous.comp continuous_snd)))
  have mem (s t : I) : H (s,t) ∈ Ω := by
    apply hε
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f t,⟨t,rfl⟩,?_⟩
    change dist (f t + (s:ℝ) • (g t - f t)) (f t) < ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt (by rw [←dist_eq_norm]; exact hv t)
  have last (t : I) : H (1,t) = g t := by simp [H]
  have hold (t : I) : g t ∈ Ω := (last t) ▸ mem 1 t
  let q : Path x y :=
    { toFun := fun t => ⟨g t,hold t⟩
      continuous_toFun := (hg.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (g0.trans h0)
      target' := Subtype.ext (g1.trans h1) }
  refine ⟨q,?_,?_⟩
  · refine ⟨{
      toFun := fun st => ⟨H st,mem st.1 st.2⟩
      continuous_toFun := hc.subtype_mk _
      map_zero_left := ?_
      map_one_left := fun t => Subtype.ext (last t)
      prop' := ?_ }⟩
    · intro t
      apply Subtype.ext
      change H (0,t) = f t
      simp [H]
    · intro s t ht
      apply Subtype.ext
      change H (s,t) = f t
      rcases ht with e|e
      · subst t; simp [H,g0]
      · change t = 1 at e
        subst t; simp [H,g1]
  · have hj : Function.Injective (fun t : ℝ => sheet g (t,0)) := by
      simpa only [sheet_zero] using gj
    obtain ⟨w,hw,hm,hi⟩ := uniform ho (smooth hg).continuous hj (read hg gt)
      (fun t => by rw [sheet_zero];exact hold t)
    exact ⟨sheet g,w,hw,smooth hg,read hg gt,hm,embedding (smooth hg).continuous hi,
      fun t => sheet_zero t⟩

theorem prescribed (ho : IsOpen Ω) (hxy : x ≠ y) (A : Path o x) (B : Path o y) (w : Pi1 o) :
    ∃ p : Path x y, Band p ∧ loop ((A.trans p).trans B.symm) = w := by
  obtain ⟨γ,hγ⟩ := prescribe A B w
  obtain ⟨p,hp,bp⟩ := embedded ho hxy γ
  refine ⟨p,bp,?_⟩
  have e : route γ = route p := Quotient.sound hp
  change route _ = _ at hγ ⊢
  simp only [route_trans] at hγ ⊢
  rwa [← e]
end BK.Geo.Arc
