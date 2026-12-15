import BoundaryKernels.Thick
/-! A compact diagonal argument converts local inverses into an embedded rectangle. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff unitInterval
namespace BK.Geo.Arc

def rect (w : ℝ) : Set D := (Icc (0:ℝ) 1) ×ˢ Icc (-w) w

theorem uniform {F : D → E} {Ω : Set E} (hΩ : IsOpen Ω) (hf : Continuous F)
    (core : Function.Injective fun t : ℝ => F (t,0))
    (loc : ∀ p, LocalRead F p) (inside : ∀ t : I, F (t,0) ∈ Ω) :
    ∃ w : ℝ, 0 < w ∧ MapsTo F (rect w) Ω ∧ InjOn F (rect w) := by
  let l : D × D → D := fun z => (z.1.1,z.2.1)
  let r : D × D → D := fun z => (z.1.2,z.2.2)
  have hl : Continuous l := continuous_fst.fst.prodMk continuous_snd.fst
  have hr : Continuous r := continuous_fst.snd.prodMk continuous_snd.snd
  let K : Set D := (Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1
  let U := {z : D × D | F (l z) ∈ Ω ∧ (F (l z) = F (r z) → l z = r z)}
  have sub : K ×ˢ ({(0,0)} : Set D) ⊆ interior U := by
    rintro ⟨⟨s,t⟩,z⟩ ⟨⟨hs,ht⟩,hz⟩
    change z = (0,0) at hz
    subst z
    let x : D × D := ((s,t),(0,0))
    rw [mem_interior_iff_mem_nhds]
    have mem : ∀ᶠ y in 𝓝 x, F (l y) ∈ Ω :=
      (hf.comp hl).continuousAt (hΩ.mem_nhds (inside ⟨s,hs⟩))
    change ∀ᶠ y in 𝓝 x, F (l y) ∈ Ω ∧ (F (l y) = F (r y) → l y = r y)
    by_cases eq : s = t
    · obtain ⟨A,hA,hi⟩ := nearby (loc (l x))
      have e : r x = l x := Prod.ext eq.symm rfl
      have left : ∀ᶠ y in 𝓝 x, l y ∈ A := hl.continuousAt hA
      have right : ∀ᶠ y in 𝓝 x, r y ∈ A := hr.continuousAt (by rw [e];exact hA)
      filter_upwards [mem,left,right] with y hy ha hb
      exact ⟨hy,fun f => hi ha hb f⟩
    · have diff : ∀ᶠ y in 𝓝 x, F (l y) ≠ F (r y) :=
        (isOpen_ne_fun (hf.comp hl) (hf.comp hr)).mem_nhds (fun h => eq (core h))
      filter_upwards [mem,diff] with y hy h
      exact ⟨hy,fun e => (h e).elim⟩
  obtain ⟨_,V,_,ho,hk,hm,h⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_Icc) isCompact_singleton isOpen_interior sub
  obtain ⟨ε,he,he'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hm (mem_singleton _)))
  have bound {s t : ℝ} (hs : s ∈ Icc (-(ε/2)) (ε/2)) (ht : t ∈ Icc (-(ε/2)) (ε/2)) :
      (s,t) ∈ V := by
    apply he'
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist s 0) (dist t 0) < ε
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
    exact ⟨(abs_le.mpr hs).trans_lt (half_lt_self he),(abs_le.mpr ht).trans_lt (half_lt_self he)⟩
  refine ⟨ε/2,half_pos he,?_,?_⟩
  · rintro ⟨s,u⟩ ⟨hs,hu⟩
    exact (show ((s,s),(u,u)) ∈ U from interior_subset (h
      ⟨hk ⟨hs,hs⟩,bound hu hu⟩)).1
  · rintro ⟨s,u⟩ ⟨hs,hu⟩ ⟨t,v⟩ ⟨ht,hv⟩ eq
    exact (show ((s,t),(u,v)) ∈ U from interior_subset (h
      ⟨hk ⟨hs,ht⟩,bound hu hv⟩)).2 eq

theorem embedding {F : D → E} {w : ℝ} (hf : Continuous F) (hi : InjOn F (rect w)) :
    Topology.IsEmbedding fun t : rect w => F t := by
  letI : CompactSpace (rect w) := isCompact_iff_compactSpace.mp
    (isCompact_Icc.prod isCompact_Icc)
  exact ((hf.comp continuous_subtype_val).isClosedEmbedding
    (fun x y h => Subtype.ext (hi x.property y.property h))).isEmbedding
end BK.Geo.Arc
