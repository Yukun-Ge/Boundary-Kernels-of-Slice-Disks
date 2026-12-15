import BoundaryKernels.V9Pair
import BoundaryKernels.Transfer
import BoundaryKernels.SquareCover

/-! The geometric comparison on actual continuous maps. The local change
model is Grid.Replace, independently on each side. The comparison uses
ambient homeomorphisms which may move the boundary. -/
noncomputable section
namespace BK.V9
open Geo Square Monoid.Coprod

theorem on_exteriors {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace Z] [PathConnectedSpace B]
    {i : C(B,Y)} {j : C(B,Z)} {x : B}
    (p : PairMarking (induced i x) (induced j x)) : Grid.Result i j x := by
  obtain ⟨same,ker,_⟩ := propositionA p
  have a : Blocked (induced j x) Square.S3 := transport p.src p.right p.band_eq blocked3
  have onto : Function.Surjective (induced i x) := by
    intro y
    obtain ⟨z,rfl⟩ := p.left.surjective y
    obtain ⟨t,rfl⟩ := old_onto z
    exact ⟨p.src t,(p.fold_eq t).symm⟩
  have b : ¬ Blocked (induced i x) Square.S3 := onto_unblocked _ onto
  exact Grid.result_of_verdict ker
    ⟨same.symm,a,b,fun _ _ S D₁ _ => Pair.exclude S D₁ a b⟩

variable {B G : Type} [Group B] [Group G]

/-- The word z₁u on the boundary before gluing to the old cap. -/
def shortWord (m n : B) : Attach.Pre B :=
  tr (inl m) Attach.fresh 0 * inl (n * m⁻¹)

/-- Exact relation used by the coordinate construction. -/
def belt (f : B →* G) (m n : B) : Attach.Pre G :=
  let w := Grid.cap f (shortWord m n)
  Attach.fresh * w * (inl (f m))⁻¹ * w⁻¹

theorem identify_belt (f : B →* G) (m n : B) (e : T ≃* G)
    (hm : e μ = f m) (hn : e ν = f n) :
    ∃ φ : Disk linear ≃* Grid.presented (belt f m n),
      ∀ g, φ (inc linear g) = Grid.old (belt f m n) (e g) := by
  let E : Attach.Pre T ≃* Attach.Pre G :=
    Monoid.MulEquiv.coprodCongr e (MulEquiv.refl _)
  have gl (a : B) : Grid.cap f (inl a) = inl (f a) := rfl
  have gx : Grid.cap f Attach.fresh = Attach.fresh := Grid.fresh_value _ _
  have el (a : T) : E.toMonoidHom (inl a) = inl (e a) := rfl
  have ex : E.toMonoidHom Attach.fresh = Attach.fresh := rfl
  have rel : E.toMonoidHom (Attach.raw linear c μ) = belt f m n := by
    rw [Attach.raw,map_rel,ex,el,hm]
    change Attach.fresh * (tr (inl (f m)) Attach.fresh 0 *
      E.toMonoidHom (inl (ν * μ⁻¹))) * (inl (f m))⁻¹ *
        (tr (inl (f m)) Attach.fresh 0 * E.toMonoidHom (inl (ν * μ⁻¹)))⁻¹ = _
    unfold belt shortWord tr
    simp only [el,map_mul,map_pow,map_inv,gl,gx,hm,hn]
  have h : (Attach.R linear c μ).map E.toMonoidHom = Grid.rels (belt f m n) := by
    rw [Attach.R,Subgroup.map_normalClosure _ E.toMonoidHom E.surjective,Set.image_singleton,rel]
  exact ⟨QuotientGroup.congr _ _ E h,fun _ => rfl⟩

end BK.V9
