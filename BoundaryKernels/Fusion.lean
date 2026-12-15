import BoundaryKernels.CollarArc

/-! One ribbon strip in the actual ambient three-space, attached along its
short edges to the deleted subset. The middle subarc represents a prescribed
word with fixed whiskers. No cover or handle assumptions occur here. -/
noncomputable section
open scoped ContDiff Topology unitInterval
open Set
namespace BK.Geo.Tubular
open Arc
structure Spine (Ω : Set E) (f : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  inj : Function.Injective f
  tangent : ∀ t, (deriv f t).1 ≠ 0
  left : f 0 = Fusion.line 0
  right : f 1 = Fusion.line 1
  mid : ∀ t : ℝ, 0 < t → t < 1 → f t ∈ Ω

end BK.Geo.Tubular

namespace BK.Geo.Fusion
open Arc
variable {Ω : Set E} {d : ℝ} (h : Straight Ω) (j : Gap Ω d)
  (p : Path (start j) (stop j))

def Attached (j : Gap Ω d) (p : Path (start j) (stop j)) : Prop :=
  ∃ f : ℝ → E, Tubular.Spine Ω f ∧
  ∃ (F : D → E) (w : ℝ), F = sheet f ∧ 0 < w ∧ ContDiff ℝ ∞ F ∧ (∀ z, LocalRead F z) ∧
    (Topology.IsEmbedding fun z : rect w => F z) ∧
    (∀ z, F (0,z) = ((0,0),z) ∧ F (1,z) = ((1,0),z)) ∧
    (∀ (t : I) (z : ℝ), |z| ≤ w → (F (t,z) ∈ Ω ↔ InteriorTime t)) ∧
    ∀ s : I, F (atMid j s,0) = (p s).val

def FixedStrip (j : Gap Ω d) (p : Path (start j) (stop j)) : Prop :=
  ∃ f : ℝ → E, Tubular.Spine Ω f ∧ Flat d f ∧
  ∃ (F : D → E) (w : ℝ), F = sheet f ∧ 0 < w ∧ ContDiff ℝ ∞ F ∧ (∀ z, LocalRead F z) ∧
    (Topology.IsEmbedding fun z : rect w => F z) ∧
    (∀ z, F (0,z) = ((0,0),z) ∧ F (1,z) = ((1,0),z)) ∧
    (∀ (t : I) (z : ℝ), |z| ≤ w → (F (t,z) ∈ Ω ↔ InteriorTime t)) ∧
    ∀ s : I, F (atMid j s,0) = (p s).val

theorem inside_mid (s : I) : InteriorTime (atMid j s) :=
  ⟨j.pos.trans_le (mid_mem j s).1, (mid_mem j s).2.trans_lt (sub_lt_self _ j.pos)⟩

include h in
theorem realize_flat :
    ∃ γ : Path (start j) (stop j), p.Homotopic γ ∧ FixedStrip j γ := by
  obtain ⟨ε,he,e⟩ := clearance h j p
  obtain ⟨k,hk,kp,ke,ki,kt,flat⟩ := relative_flat j p he
  let F := sheet (centre k)
  have sf : ContDiff ℝ ∞ F := smooth (sc hk)
  have lf := read (sc hk) kt
  have cf : Function.Injective (fun t : ℝ => F (t,0)) := by simpa only [F,sheet_zero] using ki
  obtain ⟨u,hu,_,hi⟩ := uniform isOpen_univ sf.continuous cf lf (fun _ => mem_univ _)
  let w := min u (ε/2)
  have hw : 0 < w := lt_min hu (half_pos he)
  have hi' : InjOn F (rect w) := hi.mono (Set.prod_mono Subset.rfl
    (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
  have avoids (t : I) (z : ℝ) (hz : |z| ≤ w) : F (t,z) ∈ Ω ↔ InteriorTime t :=
    e t (k t) z (ke t) (hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self he)))
  let v : I × I → E := fun u =>
    lift j p (atMid j u.2) + (u.1:ℝ) • (k (atMid j u.2) - lift j p (atMid j u.2))
  have cv : Continuous v := by
    have l := ((liftc j p).comp (midc j)).comp (continuous_snd (X:=I))
    have r := ((hk.continuous.comp continuous_subtype_val).comp (midc j)).comp (continuous_snd (X:=I))
    exact l.add ((continuous_subtype_val.comp continuous_fst).smul (r.sub l))
  let H : I × I → E := fun u => level (atMid j u.2) (v u)
  have ch : Continuous H :=
    (sl.continuous.comp ((midc j).subtype_val.comp continuous_snd)).add
      ((ha.continuous.comp ((midc j).subtype_val.comp continuous_snd)).smul cv)
  have mem (r s : I) : H (r,s) ∈ Ω := by
    have t : dist (v (r,s)) (lift j p (atMid j s)) < ε := by
      simp only [v,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg r.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans_lt
        (by rw [← dist_eq_norm]; exact ke _)
    have m := (e _ _ 0 t (by simpa using he)).mpr (inside_mid j s)
    rwa [base] at m
  have first (s : I) : H (0,s) = (p s).val := by simp [H,v,middle]
  have last (s : I) : H (1,s) = F (atMid j s,0) := by
    simp [H,v,F,sheet_zero,centre]
  have a0 (r : I) : H (r,0) = (start j).val := by
    have hl : (atMid j 0 : ℝ) = d := congrArg Subtype.val (mid0 j)
    have hq := liftL j p hl.le
    simp only [H,v,hq,hl,kp.1,sub_zero,smul_zero,add_zero,level,start]
  have a1 (r : I) : H (r,1) = (stop j).val := by
    have hl : (atMid j 1 : ℝ) = 1-d := congrArg Subtype.val (mid1 j)
    have hq := liftR j p hl.ge
    simp only [H,v,hq,hl,kp.2,sub_zero,smul_zero,add_zero,level,stop]
  let γ : Path (start j) (stop j) :=
    { toFun := fun t => ⟨H (1,t),mem 1 t⟩
      continuous_toFun := (ch.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := Subtype.ext (a0 1)
      target' := Subtype.ext (a1 1) }
  have sp : Tubular.Spine Ω (centre k) := by
    refine ⟨sc hk,ki,kt,?_,?_,?_⟩
    · simp [centre,level,Arc.a]
    · simp [centre,level,Arc.a]
    · intro t h₀ h₁
      let s : I := ⟨t,h₀.le,h₁.le⟩
      have e := (avoids s 0 (by simpa using hw.le)).mpr ⟨h₀,h₁⟩
      simpa only [F,sheet_zero] using e
  refine ⟨γ,?_,centre k,sp,flat,F,w,rfl,hw,sf,lf,embedding sf.continuous hi',?_,avoids,fun s => (last s).symm⟩
  · refine ⟨{
      toFun := fun u => ⟨H u,mem u.1 u.2⟩
      continuous_toFun := ch.subtype_mk _
      map_zero_left := fun t => Subtype.ext (first t)
      map_one_left := fun _ => rfl
      prop' := ?_ }⟩
    intro r t ht
    apply Subtype.ext
    change H (r,t) = (p t).val
    rcases ht with ht|ht
    · subst t;rw [p.source,a0]
    · change t = 1 at ht
      subst t;rw [p.target,a1]
  · intro z
    simp [F,sheet,centre,level,line,Arc.a]

include h in
theorem realize :
    ∃ γ : Path (start j) (stop j), p.Homotopic γ ∧ Attached j γ := by
  obtain ⟨γ,e,f,g,_,r⟩ := realize_flat h j p
  exact ⟨γ,e,f,g,r⟩

/- Every marked word, not just a freely homotopic loop. -/
include h in
theorem prescribed {o : Ω} (A : Path o (start j)) (B : Path o (stop j)) (w : Pi1 o) :
    ∃ γ : Path (start j) (stop j), Attached j γ ∧ loop ((A.trans γ).trans B.symm) = w ∧
    ∀ m : Pi1 (stop j), along (route (A.trans γ)) m = w * along (route B) m * w⁻¹ := by
  obtain ⟨p,hp⟩ := prescribe A B w
  obtain ⟨γ,e,hg⟩ := realize h j p
  have he : route p = route γ := Quotient.sound e
  have exact_word : loop ((A.trans γ).trans B.symm) = w := by
    change route _ = _ at hp ⊢
    simp only [route_trans] at hp ⊢
    rwa [← he]
  exact ⟨γ,hg,exact_word,fun m => transported A B γ m w exact_word⟩

end BK.Geo.Fusion
