import BoundaryKernels.AtTime

/-! An elementary saddle in a literal product. It suffices to check
the deletions in the two spatial levels. The four-dimensional maps,
their normal kernel and the onto result at the far end are deduced. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cut
open Grid Strip

section
variable {A G H : Type} [Group A] [Group G] [Group H] (l : A →* G) (r : A →* H)

theorem fromLeft (h : Function.Surjective r) : Function.Surjective (Push.left l r) := by
  let Q := (Push.left l r).range
  have q (x : H) : Push.right l r x ∈ Q := by
    obtain ⟨t,rfl⟩ := h x
    exact ⟨l t,Push.glue l r t⟩
  let f := (Push.left l r).rangeRestrict
  let g := (Push.right l r).codRestrict Q q
  let w := Push.descend l r f g (fun t => Subtype.ext (Push.glue _ _ _))
  have e : Q.subtype.comp w = MonoidHom.id _ := Push.unique _ _ rfl rfl
  intro a
  obtain ⟨b,hb⟩ := (w a).property
  exact ⟨b,hb.trans (DFunLike.congr_fun e a)⟩

theorem pushed {a : A} (h : Saddle r a) : Saddle (Push.left l r) (l a) := by
  refine ⟨fromLeft _ _ h.1,le_antisymm ?_ ?_⟩
  · let N := Subgroup.normalClosure {l a}
    let v := QuotientGroup.mk' N
    have h1 : v (l a) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    obtain ⟨g,hg⟩ := descend h (v.comp l) h1
    let f := Push.descend l r v g (fun t => (DFunLike.congr_fun hg t).symm)
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    change f (Push.left l r x) = 1
    rw [show Push.left l r x = 1 from hx,map_one]
  · apply Subgroup.normalClosure_le_normal
    apply singleton_subset_iff.mpr
    change Push.left l r (l a) = 1
    rw [Push.glue,kill h,map_one]
end

variable {X : Type} [TopologicalSpace X] (s : Step X)
  [PathConnectedSpace s.A] [PathConnectedSpace s.B] [PathConnectedSpace s.Z]

theorem saddle (z : s.Z) (p : Pi1 z) (h : Saddle (induced (new s) z) p) :
    Saddle (induced (beginAt s) (old s z)) (induced (old s) z p) := by
  obtain ⟨e,d,f,_⟩ := join s z
  have H := pushed (induced (old s) z) _ h
  refine ⟨?_,Eq.trans ?_ H.2⟩
  · intro a
    obtain ⟨b,hb⟩ := H.1 (e.symm (d a))
    exact ⟨b,d.injective ((f b).symm.trans (e.apply_eq_iff_eq_symm_apply.mpr hb))⟩
  · ext a
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← d.map_eq_one_iff,← f,e.map_eq_one_iff]

theorem outgoing (z : s.Z) (h : Function.Surjective (induced (old s) z)) :
    Function.Surjective (induced (endAt s) (new s z)) := by
  obtain ⟨e,_,_,g⟩ := join s z
  intro a
  obtain ⟨b,hb⟩ := fromRight (induced (old s) z) (induced (new s) z) h (e.symm a)
  exact ⟨b,(g b).symm.trans (e.apply_eq_iff_eq_symm_apply.mpr hb)⟩

end BK.Geo.Cut
