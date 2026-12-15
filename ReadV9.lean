import BoundaryKernels

/-! Standalone statement checks. This client imports the project and supplies
no facts to it. In the final example both modules and their map are constructed
from the group data. Both existential conclusions use that same map. -/
noncomputable section
open BK BK.V9 BK.Aff BK.Prescribe BK.Rational BK.Height
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512

#print BK.Square.linear
#print BK.V9.shortWord
#print BK.V9.PairMarking
#check BK.V9.square_pair
#check BK.V9.propositionA
#print BK.Geo.Skin.Ball.Seed
#print BK.Geo.Skin.Ready
#print BK.Geo.Skin.Ball.RegularDisk
#print BK.Geo.Skin.Ball.Seed.Construction
#print BK.Geo.Skin.Ball.Seed.carries
#print BK.Geo.Grid.Result
#print BK.Geo.Grid.Replace
#print BK.Geo.Grid.Insertion
#print BK.Geo.Pair.Models
#print BK.Geo.Pair.Carries
#print BK.StableIso
#check BK.V9.propositionA_disk
#print axioms BK.V9.propositionA_disk

#print BK.Prescribe.Meridian
#print BK.Aff.Represents
#print BK.defect
#print BK.Failures
#print BK.LeastOrder
#print BK.Height.Levels
#print BK.V9.Vanishes
#print BK.V9.Detected
#print BK.V9.Principal
#check BK.V9.integral_purity
#check BK.V9.rational_purity
#check BK.V9.metabelian_splitting
#check BK.V9.metabelian_detection
#check BK.V9.finite_order
#check BK.V9.height_to_finite
#print axioms BK.V9.metabelian_splitting
#print axioms BK.V9.height_to_finite

example {B G : Type} [Group B] [Group G] [Group.FG B] {b : B} {m : G}
    (K : Meridian b) (M : Meridian m) (i : B →* G) (hb : i b = m) :
    ∃ I : Canon K t →ₗ[L] Canon M t,
      (universal M t).comp i = (linear I).comp (universal K t) ∧
      (∀ h l, Levels I h l → 0 < h-l →
        (∃ (F : Type) (_ : Group F) (_ : Finite F),
          derivedSeries F 2 = ⊥ ∧ 0 < defect i F) ∧ ∃ n, LeastOrder i n) ∧
      (∀ [Module.Finite L (Canon M t)], Module.IsTorsion L (Canon M t) →
        Vanishes i → ∃ W : Submodule L (Canon M t), IsCompl (LinearMap.range I) W) := by
  have hβ := represents K t
  have hρ := represents M t
  obtain ⟨I,e,_⟩ := hβ.2 _ ((universal M t).comp i)
    (by rw [MonoidHom.comp_apply,hb,hρ.1])
  exact ⟨I,e.symm,fun _ _ H pos => height_to_finite K M hb hβ hρ e.symm H pos,
    fun ht z => metabelian_splitting K M hb hβ hρ e.symm ht z⟩
