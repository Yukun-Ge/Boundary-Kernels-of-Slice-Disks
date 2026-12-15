import BoundaryKernels.Transfer
import BoundaryKernels.Join

/-! Capping a relative presentation. Arbitrary boundary homomorphism,
including homomorphisms with a proper image or nontrivial kernel. -/
namespace BK.Geo.Grid
open Monoid.Coprod
variable {B G F : Type} [Group B] [Group G] [Group F]

theorem extended {f g : Attach.Pre G →* F}
    (h : ∀ x : G, f (inl x) = g (inl x))
    (e : f Attach.fresh = g Attach.fresh) : f = g := by
  apply Monoid.Coprod.hom_ext (MonoidHom.ext h)
  apply FreeGroup.ext_hom
  rintro ⟨⟩
  exact e

abbrev proj (r : Attach.Pre G) := QuotientGroup.mk' (rels r)
lemma relation (r : Attach.Pre G) : proj r r = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

lemma eliminate (r : Attach.Pre G) (f : Attach.Pre G →* F) (h : f r = 1) :
    ∃ g : presented r →* F, g.comp (proj r) = f :=
  ⟨QuotientGroup.lift _ f (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (show r ∈ f.ker from h))),rfl⟩

theorem capping (i : B →* G) (r : Attach.Pre B) :
    ∃ e : presented (cap i r) ≃* Push.Amalg i (old r),
      (∀ g, e (old _ g) = Push.left _ _ g) ∧
      ∀ x, e (old _ (i x)) = Push.right _ _ (old r x) := by
  let l := Push.left i (old r)
  let u := Push.right i (old r)
  let j := substitute l (u (proj r Attach.fresh))
  have eq : j.comp (cap i) = u.comp (proj r) := by
    apply extended
    · intro x
      exact Push.glue i (old r) x
    · change j (substitute _ _ Attach.fresh) = _
      rw [fresh_value]
      exact fresh_value l _
  have kill : j (cap i r) = 1 := by
    rw [←MonoidHom.comp_apply,eq,MonoidHom.comp_apply,relation,map_one]
  obtain ⟨e,he⟩ := eliminate _ _ kill
  have eq2 : (proj (cap i r)).comp (cap i) r = 1 := relation _
  obtain ⟨k,hk⟩ := eliminate _ _ eq2
  have gl (x : B) : old (cap i r) (i x) = k (old r x) :=
    (DFunLike.congr_fun hk (inl x)).symm
  let d := Push.descend i (old r) (old (cap i r)) k gl
  have a (x : G) : e (old (cap i r) x) = l x := DFunLike.congr_fun he (inl x)
  have de : d.comp e = MonoidHom.id _ := by
    apply QuotientGroup.monoidHom_ext
    apply extended
    · intro x
      change d (e (old (cap i r) x)) = old (cap i r) x
      rw [a];rfl
    · change d (e (proj (cap i r) Attach.fresh)) = proj _ Attach.fresh
      rw [← MonoidHom.comp_apply e,he]
      have z := DFunLike.congr_fun hk Attach.fresh
      change k (proj r Attach.fresh) = proj _ (substitute _ Attach.fresh Attach.fresh) at z
      rw [fresh_value] at z
      rw [show j Attach.fresh = _ from fresh_value l (u (proj r Attach.fresh))]
      exact z
  have ed : e.comp d = MonoidHom.id _ := by
    apply Push.unique i (old r)
    · exact MonoidHom.ext a
    · change e.comp k = u
      apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective (rels r))).mp
      rw [MonoidHom.comp_assoc,show k.comp (proj r) = _ from hk,
        ←MonoidHom.comp_assoc,he,eq]
  exact ⟨{ e with invFun := d, left_inv := fun x => DFunLike.congr_fun de x, right_inv := fun x => DFunLike.congr_fun ed x },
    a,fun x => (a _).trans (Push.glue _ _ x)⟩
end BK.Geo.Grid
