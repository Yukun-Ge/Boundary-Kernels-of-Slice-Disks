import BoundaryKernels.Frames
import BoundaryKernels.Handle

/-!
The one-simply-connected-patch case of Seifert–van Kampen for
topological spaces, proved by subdivision. In particular, the equality
of normal subgroups is deduced from the cover, not specified as data.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
variable {X F : Type} [TopologicalSpace X] [Group F]
  {U V : Set X} (D : OpenPair U V) (z : ↥(U ∩ V))

abbrev seam := induced (lhs U V) z
abbrev out := induced (inc U) (lhs U V z)

theorem dies [SimplyConnectedSpace V] (a : Pi1 z) : out z (seam z a) = 1 := by
  have h : induced (rhs U V) z a = 1 :=
    @Subsingleton.elim (Path.Homotopic.Quotient (rhs U V z) (rhs U V z)) _ _ _
  have e : out z (seam z a) = induced (inc V) (rhs U V z) (induced (rhs U V) z a) := by
    obtain ⟨p,rfl⟩ := loop_rep a
    rfl
  rw [e,h,map_one]

variable [PathConnectedSpace U] [PathConnectedSpace (↥(U ∩ V))]

include D in
theorem extend_killing (f : Pi1 (lhs U V z) →* F) (h : ∀ a, f (seam z a) = 1) :
    ∃ q : Pi1 ((inc U) (lhs U V z)) →* F, q.comp (out z) = f := by
  have ho : Join.Agree (readFrame (onFirst z) f) (fun _ => 1) V := by
    intro p hp
    let q : C(I,↥(U ∩ V)) :=
      ⟨fun t => ⟨(p t).val,(p t).property,hp t⟩,
        (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
    have e : label (onFirst z) p = seam z (label (based z) q) :=
      via (lhs U V) (based z) (onFirst z) (first_seam z) q
    change f (label (onFirst z) p) = (1 : F)⁻¹ * 1
    rw [e,h,inv_mul_cancel]
  obtain ⟨q,_,hq,_⟩ := extend_rule D _ (first_unit z) f _ ho
  exact ⟨q,hq⟩

include D in
theorem kernel_le {N : Subgroup (Pi1 (lhs U V z))} [N.Normal]
    (h : ∀ a, seam z a ∈ N) : (out z).ker ≤ N := by
  let f := QuotientGroup.mk' N
  obtain ⟨q,hq⟩ := extend_killing D z f (fun a => (QuotientGroup.eq_one_iff _).mpr (h a))
  intro a ha
  change out z a = 1 at ha
  apply (QuotientGroup.eq_one_iff _).mp
  change f a = 1
  rw [← hq,MonoidHom.comp_apply,ha,map_one]

include D in
theorem vanKampen [SimplyConnectedSpace V] :
    Function.Surjective (out z) ∧
    (out z).ker = Subgroup.normalClosure (Set.range (seam z)) := by
  refine ⟨onto_of_open z D,le_antisymm (kernel_le D z
    (fun a => Subgroup.subset_normalClosure (Set.mem_range_self a))) ?_⟩
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a,rfl⟩
  exact dies z a

include D in
theorem saddle_of_generator [SimplyConnectedSpace V] (a : Pi1 z)
    (h : ∀ p : Pi1 z, ∃ n : ℤ, p = a ^ n) :
    Saddle (out z) (seam z a) := by
  refine ⟨(vanKampen D z).1,le_antisymm (kernel_le D z ?_) ?_⟩
  · intro p
    obtain ⟨n,rfl⟩ := h p
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) _
  · apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (dies z a)

end BK.Geo.Grid

