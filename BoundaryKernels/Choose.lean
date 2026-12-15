import BoundaryKernels.Letter

/-! Produce one word before quantifying over possible extensions. -/
noncomputable section
namespace BK.Prescribe
open Function Subgroup Interp
variable {G S : Type} [Group G] [Group S]

structure Meridian (m : G) where
  wind : G →* Multiplicative ℤ
  unit : wind m = Multiplicative.ofAdd (1 : ℤ)
  generates : normalClosure {m} = ⊤

theorem Meridian.survives {m : G} (t : Meridian m) [Nontrivial S] (q : G →* S)
    (h : Surjective q) : q m ≠ 1 := by
  intro hm
  have e : normalClosure {m} ≤ q.ker :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr hm)
  rw [t.generates] at e
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  obtain ⟨x,rfl⟩ := h s
  exact hs (e (mem_top x))

theorem Meridian.zero {m : G} (t : Meridian m) (a : Co G) : t.wind (letters G a) = 1 := by
  have h := map_derived t.wind a.property
  have he : derivedSeries (Multiplicative ℤ) 1 = ⊥ := by
    exact le_bot_iff.mp (Abelianization.commutator_subset_ker
      (MonoidHom.id (Multiplicative ℤ)))
  rw [he,mem_bot] at h
  exact h

structure Values (E : Set (G →* S)) (m : G) (a : ℕ) (u : P G) : Prop where
  depth : u ∈ derivedSeries _ a
  neutral : ∀ N ∈ keep E, u ∈ N
  active : ∀ q ∈ E, ev q 1 u * q m ≠ q m * ev q 1 u

variable [IsSimpleGroup S] (ha : Nonabelian S)
include ha in
theorem separate (s : S) (hs : s ≠ 1) : ∃ g, g * s ≠ s * g := by
  by_contra! h
  have e := mem_center_iff.mpr h
  rw [centerless ha,mem_bot] at e
  exact hs e

include ha in
theorem choose_word [Finite S] [Group.FG G] {m : G} (t : Meridian m)
    {E : Set (G →* S)} (sel : Selection E) (a : ℕ) :
    ∃ u, Values E m a u := by
  classical
  letI := finite_hom (G := G) (F := S)
  let k : ↥E → Subgroup (P G) := fun q => (ev q.val 1).ker
  let I := ↥(Set.range k)
  haveI : Finite I := Set.finite_coe_iff.mpr (Set.finite_range k)
  have pick (i : I) : ∃ q : ↥E, k q = i.val := i.property
  choose r hr using pick
  let f : I → P G →* S := fun i => ev (r i).val 1
  have hf (i : I) : Surjective (f i) := ev_onto ha (sel.onto _ (r i).property) 1
  have hi : Injective (fun i => (f i).ker) := by
    intro i j he
    exact Subtype.ext ((hr i).symm.trans (he.trans (hr j)))
  have g (i : I) : ∃ b, b * (r i).val m ≠ (r i).val m * b :=
    separate ha _ (t.survives _ (sel.onto _ (r i).property))
  choose c hc using g
  obtain ⟨u,hu,hk,he⟩ := simultaneous ha f hf hi (keep E) (keep_finite E) (keep_normal E)
    (fun i => avoid ha sel _ (r i).property) a c
  refine ⟨u,hu,hk,?_⟩
  intro p hp
  let i : I := ⟨k ⟨p,hp⟩,⟨⟨p,hp⟩,rfl⟩⟩
  have hl : (ev p 1).ker ≤ (ev (r i).val 1).ker := (hr i).symm.le
  obtain ⟨_,e,eq⟩ := detected ha p _ 1 (sel.onto _ (r i).property) hl
  have v : ev p 1 u = e (c i) := by
    rw [eq,← he i]
    have v' := DFunLike.congr_fun (natural e.toMonoidHom (r i).val 1) u
    rw [map_one] at v'
    exact v'.symm
  rw [v,eq,MonoidHom.comp_apply]
  change e _ * e _ ≠ e _ * e _
  rw [← map_mul,← map_mul]
  exact fun eq' => hc i (e.injective eq')

end BK.Prescribe
