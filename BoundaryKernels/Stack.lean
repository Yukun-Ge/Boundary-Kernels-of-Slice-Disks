import BoundaryKernels.Bridge
import BoundaryKernels.QuadHeight

/-! A criterion for placing an actual double mapping cylinder in
three-space times the real line. No compactness of the complements is
required. The closed time strips give the induced topology. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Bridge
abbrev W := E × ℝ

lemma recover {J : Type} [TopologicalSpace J] {f : J → W} (c : Continuous f)
    (h : ∀ S, IsClosed S → ∃ U, IsClosed U ∧ f ⁻¹' U = S) : IsInducing f := by
  rw [isInducing_iff,TopologicalSpace.ext_iff]
  intro S
  rw [isOpen_induced_iff]
  constructor
  · intro g
    obtain ⟨U,t,e⟩ := h _ g.isClosed_compl
    exact ⟨Uᶜ,t.isOpen_compl,by rw [preimage_compl,e,compl_compl]⟩
  rintro ⟨v,u,rfl⟩
  exact u.preimage c

variable {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  {a : C(K,X)} {b : C(K,Y)}
structure Stack (a : C(K,X)) (b : C(K,Y)) where
  l : C(X,W)
  r : C(Y,W)
  j : C(K,E)
  s : ℝ
  el : IsEmbedding l
  er : IsEmbedding r
  ej : IsEmbedding j
  left : ∀ x, (l x).2 ≤ s
  right : ∀ y, s+1 ≤ (r y).2
  endL : ∀ k, l (a k) = (j k,s)
  endR : ∀ k, r (b k) = (j k,s+1)
  allL : ∀ x, (l x).2 = s → x ∈ range a
  allR : ∀ y, (r y).2 = s+1 → y ∈ range b

namespace Stack
variable (d : Stack a b)
def mid : C(K × I,W) :=
  ⟨fun q => (d.j q.1,d.s+q.2),
    (d.j.continuous.comp continuous_fst).prodMk (continuous_const.add continuous_snd.subtype_val)⟩
lemma em : IsEmbedding d.mid := by
  let v : ℝ ≃ₜ ℝ :=
    { toFun := fun x => d.s+x
      invFun := fun x => x-d.s
      left_inv := by intro t;simp
      right_inv := by intro t;simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have g : IsEmbedding (fun t : I => d.s+t) := v.isEmbedding.comp IsEmbedding.subtypeVal
  exact d.ej.prodMap g
lemma ml (k : K) : d.mid (k,0) = d.l (a k) := by rw [d.endL];simp [mid]
lemma mr (k : K) : d.mid (k,1) = d.r (b k) := (d.endR k).symm
def put := glue a b d.l d.r d.mid d.ml d.mr
lemma pl (x : X) : d.put (L a b x) = d.l x := rfl
lemma pr (y : Y) : d.put (R a b y) = d.r y := rfl
lemma pm (q : K × I) : d.put (edge a b q) = d.mid q := rfl
lemma mb (k : K) (t : I) : (d.mid (k,t)).2 ∈ Icc d.s (d.s+1) :=
  ⟨le_add_of_nonneg_right t.2.1,add_le_add_left t.2.2 _⟩

lemma left_slice (z : J a b) (v : (d.put z).2 ≤ d.s) : z ∈ range (L a b) := by
  revert v
  refine casesJ a b (P:=fun p => (d.put p).2 ≤ d.s → p ∈ range (L a b))
    (fun x _ => mem_range_self _) ?_ ?_ z
  · intro y t
    rw [pr] at t
    linarith [d.right y]
  intro k t h
  rw [pm] at h
  change d.s + (t:ℝ) ≤ d.s at h
  have e : t = 0 := Subtype.ext (show (t:ℝ) = 0 by linarith [t.2.1])
  rw [e,Bridge.low]
  exact mem_range_self _

lemma right_slice (z : J a b) (v : d.s+1 ≤ (d.put z).2) : z ∈ range (R a b) := by
  revert v
  refine casesJ a b (P:=fun p => d.s+1 ≤ (d.put p).2 → p ∈ range (R a b))
    ?_ (fun y _ => mem_range_self _) ?_ z
  · intro x t
    rw [pl] at t
    linarith [d.left x]
  intro k t h
  rw [pm] at h
  change d.s+1 ≤ d.s+(t:ℝ) at h
  have e : t = 1 := Subtype.ext (show (t:ℝ) = 1 by linarith [t.2.2])
  rw [e,Bridge.high]
  exact mem_range_self _

lemma mid_slice (z : J a b) (v : (d.put z).2 ∈ Icc d.s (d.s+1)) : z ∈ range (edge a b) := by
  revert v
  refine casesJ a b (P:=fun p => (d.put p).2 ∈ Icc d.s (d.s+1) → p ∈ range (edge a b))
    ?_ ?_ (fun k t _ => mem_range_self _) z
  · intro x h
    obtain ⟨k,rfl⟩ := d.allL x (le_antisymm (d.left x) h.1)
    exact ⟨(k,0),low a b k⟩
  intro y h
  obtain ⟨k,rfl⟩ := d.allR y (le_antisymm h.2 (d.right y))
  exact ⟨(k,1),high a b k⟩

lemma inj : Function.Injective d.put := by
  intro x y e
  rcases le_or_gt (d.put x).2 d.s with u|u
  · have k : (d.put y).2 ≤ d.s := by rwa [←e]
    obtain ⟨z,rfl⟩ := d.left_slice _ u
    obtain ⟨w,rfl⟩ := d.left_slice _ k
    exact congrArg _ (d.el.injective (show d.l z = d.l w from e))
  rcases le_or_gt (d.s+1) (d.put x).2 with v|v
  · have k : d.s+1 ≤ (d.put y).2 := by rwa [←e]
    obtain ⟨z,rfl⟩ := d.right_slice _ v
    obtain ⟨w,rfl⟩ := d.right_slice _ k
    exact congrArg _ (d.er.injective (show d.r z = d.r w from e))
  have k : (d.put y).2 ∈ Icc d.s (d.s+1) := by rw [←e];exact ⟨u.le,v.le⟩
  obtain ⟨z,rfl⟩ := d.mid_slice x ⟨u.le,v.le⟩
  obtain ⟨w,rfl⟩ := d.mid_slice _ k
  exact congrArg _ (d.em.injective (show d.mid z = d.mid w from e))

lemma embedded : IsEmbedding d.put := by
  refine ⟨recover d.put.continuous ?_,d.inj⟩
  intro S h
  obtain ⟨U,u,e⟩ := d.el.isInducing.isClosed_iff.mp (h.preimage (L a b).continuous)
  obtain ⟨V,v,f⟩ := d.er.isInducing.isClosed_iff.mp (h.preimage (R a b).continuous)
  obtain ⟨M,m,g⟩ := d.em.isInducing.isClosed_iff.mp (h.preimage (edge a b).continuous)
  refine ⟨(U ∩ {p : W | p.2 ≤ d.s}) ∪ (V ∩ {p : W | d.s+1 ≤ p.2}) ∪
      (M ∩ {p : W | p.2 ∈ Icc d.s (d.s+1)}),
    ((u.inter (isClosed_le continuous_snd continuous_const)).union
      (v.inter (isClosed_le continuous_const continuous_snd))).union
      (m.inter (isClosed_Icc.preimage continuous_snd)),?_⟩
  have l0 (x : X) : d.l x ∈ U ↔ L a b x ∈ S := Set.ext_iff.mp e x
  have r0 (y : Y) : d.r y ∈ V ↔ R a b y ∈ S := Set.ext_iff.mp f y
  have m0 (p : K × I) : d.mid p ∈ M ↔ edge a b p ∈ S := Set.ext_iff.mp g p
  ext z
  constructor
  · rintro ((⟨p,k⟩|⟨p,k⟩)|⟨p,k⟩)
    · obtain ⟨x,rfl⟩ := d.left_slice z k
      exact (l0 x).mp p
    · obtain ⟨y,rfl⟩ := d.right_slice z k
      exact (r0 y).mp p
    obtain ⟨q,rfl⟩ := d.mid_slice z k
    exact (m0 q).mp p
  refine casesJ a b (P:=fun z => z ∈ S → z ∈ d.put ⁻¹' _) ?_ ?_ ?_ z
  · exact fun x t => .inl (.inl ⟨(l0 x).mpr t,d.left x⟩)
  · exact fun y t => .inl (.inr ⟨(r0 y).mpr t,d.right y⟩)
  exact fun k t h => .inr ⟨(m0 (k,t)).mpr h,d.mb k t⟩
end Stack
end BK.Geo.Round
