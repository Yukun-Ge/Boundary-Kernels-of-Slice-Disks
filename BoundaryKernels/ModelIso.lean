import BoundaryKernels.FreeBirth
import BoundaryKernels.Descent
import BoundaryKernels.Ordered

/-! General one-relator presentation at the capped forward level. -/
namespace BK.Geo.Grid
open Monoid.Coprod
variable {G P H : Type} [Group G] [Group P] [Group H]

def substitute (u : G →* P) (x : P) : Attach.Pre G →* P :=
  lift u (FreeGroup.lift (fun _ : Unit => x))

lemma fresh_value (u : G →* P) (x : P) : substitute u x Attach.fresh = x := by
  simp [substitute,Attach.fresh]

theorem free_iso (u : G →* P) (x : P) (hu : Birth u x) (eu : Determines u x) :
    Function.Bijective (substitute u x) := by
  obtain ⟨f,hf,hx⟩ := hu (Attach.Pre G) inl Attach.fresh
  have le : f.comp (substitute u x) = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext hf
    apply FreeGroup.ext_hom
    rintro ⟨⟩
    change f (substitute u x Attach.fresh) = Attach.fresh
    rw [fresh_value,hx]
  have ri : (substitute u x).comp f = MonoidHom.id _ := by
    apply eu
    · rw [MonoidHom.comp_assoc,hf];rfl
    · rw [MonoidHom.comp_apply,hx,fresh_value];rfl
  exact ⟨Function.LeftInverse.injective (g:=f) (fun a => DFunLike.congr_fun le a),
    Function.RightInverse.surjective (g:=f) (fun a => DFunLike.congr_fun ri a)⟩

abbrev rels (r : Attach.Pre G) := Subgroup.normalClosure ({r} : Set (Attach.Pre G))
abbrev presented (r : Attach.Pre G) := Attach.Pre G ⧸ rels r
def old (r : Attach.Pre G) : G →* presented r := (QuotientGroup.mk' _).comp inl

theorem presentation (u : G →* P) (x : P) (hu : Birth u x) (eu : Determines u x)
    (v : P →* H) (r : Attach.Pre G) (hv : Saddle v (substitute u x r)) :
    ∃ e : presented r ≃* H, ∀ a, e (old r a) = v (u a) := by
  let d := MulEquiv.ofBijective (substitute u x) (free_iso u x hu eu)
  let F := v.comp d.toMonoidHom
  let p := QuotientGroup.mk' (rels r)
  have hk : rels r ≤ F.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (show v (substitute u x r) = 1 from kill hv))
  let L := QuotientGroup.lift _ F hk
  have hl : (p.comp d.symm.toMonoidHom) (substitute u x r) = 1 := by
    change p (d.symm (d r)) = 1
    rw [d.symm_apply_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  obtain ⟨T,hT⟩ := descend hv _ hl
  have hleft : Function.LeftInverse T L := by
    intro z
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (rels r) z
    change (T.comp v) (d w) = p w
    rw [hT,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,d.symm_apply_apply]
  have hright : Function.Surjective L := by
    intro z
    obtain ⟨w,rfl⟩ := hv.1 z
    obtain ⟨a,rfl⟩ := d.surjective w
    exact ⟨p a,rfl⟩
  exact ⟨MulEquiv.ofBijective L ⟨hleft.injective,hright⟩,fun _ => rfl⟩

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem forward_iso (u : Step Y X) (v : Step X Z) (y : Y)
    (c : Crossing u.U u.V) (δ : Path (u.collar.core y) (lhs u.U u.V c.start))
    (du : SimplyConnectedSpace u.V) (dv : SimplyConnectedSpace v.V)
    (belt : Belt (↥(v.U ∩ v.V))) (r : Attach.Pre (Pi1 y))
    (ha : v.Attached (u.arrow y) (substitute (induced u.arrow y) (u.fresh y c δ) r) belt) :
    ∃ e : presented r ≃* Pi1 ((v.arrow.comp u.arrow) y),
      ∀ a, e (old r a) = induced (v.arrow.comp u.arrow) y a := by
  obtain ⟨e,he⟩ := presentation _ _ (u.free y c δ) (u.determines y c δ du)
    _ r (v.saddle _ dv belt _ ha)
  exact ⟨e,fun a => (he a).trans (induced_comp _ _ _ _).symm⟩
end BK.Geo.Grid
