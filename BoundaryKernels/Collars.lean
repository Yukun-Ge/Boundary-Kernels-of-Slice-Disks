import BoundaryKernels.Meridian

/-! Thickening an old piece to an open neighbourhood and changing the
basepoint to the seam. The deformation, rather than a group isomorphism,
is the datum. -/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V : Set X}

structure Collar (Y : Type) [TopologicalSpace Y] (U : Set X) where
  core : C(Y,U)
  ret : C(U,Y)
  retract : ∀ t, ret (core t) = t
  hom : C(I × U,U)
  start : ∀ t, hom (0,t) = core (ret t)
  finish : ∀ t, hom (1,t) = t
  fixed : ∀ s t, hom (s,core t) = core t

namespace Collar
variable (c : Collar Y U) (y : Y)

def arrow : C(Y,X) := (inc U).comp c.core

def retractLoop (p : Path (c.core y) (c.core y)) : Path y y :=
  (p.map c.ret.continuous).cast (c.retract y).symm (c.retract y).symm

theorem return_loop (p : Path (c.core y) (c.core y)) :
    ((c.retractLoop y p).map c.core.continuous).Homotopic p := by
  refine ⟨{
    toFun := fun st => c.hom (st.1,p st.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => c.start (p t)
    map_one_left := fun t => c.finish (p t)
    prop' := ?_ }⟩
  intro s t ht
  change c.hom (s,p t) = c.core (c.ret (p t))
  rcases ht with h|h
  · subst t
    rw [p.source,c.fixed,c.retract]
  · change t = 1 at h
    subst t
    rw [p.target,c.fixed,c.retract]

def equiv : Pi1 y ≃* Pi1 (c.core y) :=
  MulEquiv.ofBijective (induced c.core y)
    ⟨split_inj c.core c.ret (ContinuousMap.ext c.retract) y, by
      intro a
      obtain ⟨p,rfl⟩ := loop_rep a
      refine ⟨loop (c.retractLoop y p),?_⟩
      exact Quotient.sound (c.return_loop y p)⟩

variable (z : ↥(U ∩ V)) (δ : Path (c.core y) (lhs U V z))

def source (δ : Path (c.core y) (lhs U V z)) : Pi1 y ≃* Pi1 (lhs U V z) :=
  (c.equiv y).trans (along (route δ)).symm

def target (δ : Path (c.core y) (lhs U V z)) : Pi1 (c.arrow y) ≃* Pi1 z.val :=
  (along (travel (inc U) (route δ))).symm

theorem commute (a : Pi1 y) :
    c.target y z δ (induced c.arrow y a) = out z (c.source y z δ a) := by
  apply (along (travel (inc U) (route δ))).injective
  change along _ ((along (travel (inc U) (route δ))).symm _) =
    along _ (induced (inc U) (lhs U V z) ((along (route δ)).symm (c.equiv y a)))
  rw [MulEquiv.apply_symm_apply,← along_map,MulEquiv.apply_symm_apply]
  exact induced_comp _ _ _ _

include δ in
theorem onto (D : OpenPair U V) [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↥(U ∩ V))] : Function.Surjective (induced c.arrow y) := by
  intro t
  obtain ⟨s,hs⟩ := onto_of_open z D (c.target y z δ t)
  refine ⟨(c.source y z δ).symm s, (c.target y z δ).injective ?_⟩
  rw [c.commute,MulEquiv.apply_symm_apply,hs]

end Collar

namespace Change
variable {A B P Q : Type} [Group A] [Group B] [Group P] [Group Q]
  {f : A →* B} {g : P →* Q} (a : A ≃* P) (b : B ≃* Q)
  (comm : ∀ x, b (f x) = g (a x))
include a b comm

theorem birth {z : Q} (h : Birth g z) : Birth f (b.symm z) := by
  intro T _ k t
  obtain ⟨p,hp,hz⟩ := h T (k.comp a.symm.toMonoidHom) t
  refine ⟨p.comp b.toMonoidHom,MonoidHom.ext fun x => ?_,?_⟩
  · change p (b (f x)) = k x
    rw [comm,← MonoidHom.comp_apply,hp]
    exact congrArg k (a.symm_apply_apply _)
  · change p (b (b.symm z)) = t
    rw [b.apply_symm_apply,hz]

theorem saddle {r : A} (h : Saddle g (a r)) : Saddle f r := by
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨s,hs⟩ := h.1 (b t)
    refine ⟨a.symm s,b.injective ?_⟩
    rw [comm,a.apply_symm_apply,hs]
  refine ⟨onto,le_antisymm ?_ ?_⟩
  · let N := Subgroup.normalClosure ({r} : Set A)
    let p := (QuotientGroup.mk' N).comp a.symm.toMonoidHom
    have he : g.ker ≤ p.ker := by
      rw [h.2]
      apply Subgroup.normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      change QuotientGroup.mk' N (a.symm (a r)) = 1
      rw [a.symm_apply_apply]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    intro x hx
    have ht : a x ∈ g.ker := by
      change f x = 1 at hx
      rw [MonoidHom.mem_ker,← comm,hx,map_one]
    have t : QuotientGroup.mk' N (a.symm (a x)) = 1 := he ht
    rw [a.symm_apply_apply] at t
    exact (QuotientGroup.eq_one_iff _).mp t
  · apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change f r = 1
    apply b.injective
    rw [comm,kill h,map_one]

end Change
end BK.Geo.Grid

