import BoundaryKernels.Puncture

/-! Extending a common open subset by an embedded slab. The patch
and the overlap homeomorphisms are constructed, not supplied. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cuff
open Grid Arc Split

open Topology
variable {X : Type} [TopologicalSpace X] {Z D : Set X}

structure Expansion (Z D : Set X) where
  q : E → X
  emb : IsOpenEmbedding q
  op : IsOpen Z
  cover : D = Z ∪ q '' slab
  common : ∀ x ∈ slab, q x ∈ Z ↔ miss x

namespace Expansion
variable (c : Expansion Z D)

include c in
theorem sub : Z ⊆ D := le_trans subset_union_left (le_of_eq c.cover.symm)
theorem sub2 : c.q '' slab ⊆ D := le_trans subset_union_right (le_of_eq c.cover.symm)

def cut (Z D : Set X) : Set D := {x | x.val ∈ Z}
def extra : Set D := cut (c.q '' slab) D
def direct : C(↥Z,D) := ⟨fun x => ⟨x.val,c.sub x.property⟩,by fun_prop⟩
def core : ↥Z ≃ₜ cut Z D where
  toFun x := ⟨c.direct x,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem atlas : OpenPair (cut Z D) c.extra := by
  have a : IsOpen slab :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  refine ⟨c.op.preimage continuous_subtype_val,
    (c.emb.isOpenMap _ a).preimage continuous_subtype_val,fun x => ?_⟩
  exact (show x.val ∈ Z ∪ c.q '' slab from (subset_of_eq c.cover x.property))

def lift {T : Set D} {W : Set E}
    (yes : ∀ p : W, ∃ a : c.q p ∈ D, (⟨c.q p,a⟩ : D) ∈ T)
    (sur : ∀ x : T, ∃ p : W, c.q p = x.val.val) : ↥W ≃ₜ T := by
  let f : W → T := fun p => ⟨⟨c.q p,(yes p).choose⟩,(yes p).choose_spec⟩
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (c.emb.injective (congrArg (fun x : T => x.val.val) e))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨p,hp⟩ := sur x
    exact ⟨p,Subtype.ext (Subtype.ext hp)⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e,?_,?_⟩
  · exact ((c.emb.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => (yes x).choose)).subtype_mk (fun x => (yes x).choose_spec)
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply c.emb.isEmbedding.continuous_iff.mpr
    have h : (c.q ∘ Subtype.val ∘ e.symm) = (fun x : T => x.val.val) :=
      funext fun x => congrArg (fun y : T => y.val.val) (e.apply_symm_apply x)
    erw [h]
    fun_prop

def spatial : ↥slab ≃ₜ c.extra :=
  c.lift (fun p => ⟨c.sub2 (mem_image_of_mem _ p.property),mem_image_of_mem _ p.property⟩)
    (fun x => by obtain ⟨p,hp,e⟩ := x.property;exact ⟨⟨p,hp⟩,e⟩)

def overlap : ↥rim ≃ₜ ↥(cut Z D ∩ c.extra) :=
  c.lift (fun p => ⟨c.sub2 (mem_image_of_mem _ p.property.1),
    (c.common _ p.property.1).mpr p.property.2,mem_image_of_mem _ p.property.1⟩) (by
      intro x
      obtain ⟨p,hp,e⟩ := x.property.2
      exact ⟨⟨p,hp,(c.common p hp).mp (e.symm ▸ (show x.val.val ∈ Z from x.property.1))⟩,e⟩)

def patch : Patch (cut Z D) := ⟨c.extra,c.atlas,c.spatial.symm,c.overlap.symm⟩

def edge : C(↥rim,Z) :=
  ⟨fun p => ⟨c.q p,(c.common _ p.property.1).mpr p.property.2⟩,
   (c.emb.continuous.comp continuous_subtype_val).subtype_mk _⟩

include c in
theorem down [PathConnectedSpace D] : PathConnectedSpace Z :=
  letI := c.patch.toLeft
  c.core.symm.surjective.pathConnectedSpace c.core.symm.continuous

include c in
theorem up [PathConnectedSpace Z] : PathConnectedSpace D :=
  letI := c.core.surjective.pathConnectedSpace c.core.continuous
  c.patch.whole

theorem fill [PathConnectedSpace Z] :
    Saddle (induced c.direct (c.edge start)) (induced c.edge start around) := by
  letI := c.core.surjective.pathConnectedSpace c.core.continuous
  let e := MulEquiv.ofBijective _ (homeo_bij c.core (c.edge start))
  have comm (x : Pi1 (c.edge start)) :
      (MulEquiv.refl _) (induced c.direct _ x) = induced (inc (cut Z D)) (c.core _) (e x) :=
    induced_comp (c.core : C(↥Z,cut Z D)) (inc (cut Z D)) _ _
  apply Change.saddle _ _ comm
  have eq : e (induced c.edge start around) = c.patch.loopAt := by
    change induced (c.core : C(↥Z,cut Z D)) _ (induced c.edge start around) = _
    rw [←induced_comp]
    exact induced_comp (c.overlap : C(↥rim,↥(cut Z D ∩ c.extra))) (lhs _ _) start around
  erw [eq]
  exact c.patch.filled

theorem surj [PathConnectedSpace Z] (x : Z) : Function.Surjective (induced c.direct x) :=
  move_surj _ (based x (c.edge start)) c.fill.1

end Expansion
end BK.Geo.Cuff
