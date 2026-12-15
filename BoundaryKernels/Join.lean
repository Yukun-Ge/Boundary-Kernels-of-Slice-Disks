import BoundaryKernels.Naturality
import BoundaryKernels.Cone

/-! A marked van Kampen theorem for the quotient double mapping cylinder.
In particular the middle legs need not be embeddings or monomorphisms. -/
noncomputable section
namespace BK.Push
variable {A G H A' G' H' : Type} [Group A] [Group G] [Group H]
  [Group A'] [Group G'] [Group H']
  (f : A →* G) (g : A →* H) (f' : A' →* G') (g' : A' →* H')

theorem match_amalg (r : A ≃* A') (u : G ≃* G') (v : H ≃* H')
    (l : ∀ t, u (f t) = f' (r t)) (h : ∀ t, v (g t) = g' (r t)) :
    ∃ e : Amalg f g ≃* Amalg f' g',
       (∀ x, e (left f g x) = left f' g' (u x)) ∧
       (∀ y, e (right f g y) = right f' g' (v y)) := by
  have a (t : A) : left f' g' (u (f t)) = right f' g' (v (g t)) := by
    rw [l,h,glue]
  have b (t : A') : left f g (u.symm (f' t)) = right f g (v.symm (g' t)) := by
    obtain ⟨t,rfl⟩ := r.surjective t
    rw [← l,← h,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,glue]
  let e := descend f g ((left f' g').comp u.toMonoidHom) ((right f' g').comp v.toMonoidHom) a
  let d := descend f' g' ((left f g).comp u.symm.toMonoidHom) ((right f g).comp v.symm.toMonoidHom) b
  have de : d.comp e = MonoidHom.id _ :=
    unique f g (MonoidHom.ext fun x => congrArg (left f g) (u.symm_apply_apply x))
      (MonoidHom.ext fun x => congrArg (right f g) (v.symm_apply_apply x))
  have ed : e.comp d = MonoidHom.id _ :=
    unique f' g' (MonoidHom.ext fun x => congrArg (left f' g') (u.apply_symm_apply x))
      (MonoidHom.ext fun x => congrArg (right f' g') (v.apply_symm_apply x))
  exact ⟨{ e with invFun := d, left_inv := fun x => DFunLike.congr_fun de x, right_inv := fun x => DFunLike.congr_fun ed x },fun _ => rfl,fun _ => rfl⟩
end BK.Push

open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

variable [PathConnectedSpace X] [PathConnectedSpace Y] [PathConnectedSpace K]

theorem join (z : K) :
    ∃ (e : Push.Amalg (induced a z) (induced b z) ≃* Pi1 (R a b (b z)))
      (d : Pi1 (L a b (a z)) ≃* Pi1 (R a b (b z))),
      (∀ x, e (Push.left _ _ x) = d (induced (L a b) (a z) x)) ∧
      ∀ y, e (Push.right _ _ y) = induced (R a b) (b z) y := by
  let v := midIn a b z
  let l := left a b (a z)
  let r := right a b (b z)
  let t := mid a b z
  letI := connected l
  letI := connected r
  letI := connected t
  have A : l.ret.comp ((lhs _ _).comp (midIn a b)) = a :=
    ContinuousMap.ext fun _ => leftret _ _ _ half_high
  have B : r.ret.comp ((rhs _ _).comp (midIn a b)) = b :=
    ContinuousMap.ext fun _ => rightret _ _ _ half_low
  obtain ⟨u,e,h₁,g₁⟩ := align a l _ A z
  obtain ⟨w,d,h₂,g₂⟩ := align b r _ B z
  obtain ⟨q,m,n⟩ := Push.match_amalg (induced a z) (induced b z) (seam v) (rightSeam v)
    (t.equiv z) u w (fun x => (h₁ x).trans (induced_comp (midIn a b) (lhs _ _) z x))
    (fun x => (h₂ x).trans (induced_comp (midIn a b) (rhs _ _) z x))
  let k := pushout (cover a b) v
  refine ⟨(q.trans k).trans d.symm, e.trans d.symm,?_,?_⟩
  · intro x
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,m]
    exact congrArg d.symm (g₁ x).symm
  · intro y
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,n]
    exact d.symm_apply_eq.mpr (g₂ y).symm
end BK.Geo.Bridge
