import BoundaryKernels.V9Height
import Mathlib.Algebra.Module.PID

/-! The stronger splitting statement of Section 7.1.
Lift the generators of cyclic summands of the quotient, then correct their
annihilators by principal purity. -/
noncomputable section
namespace BK.V9
open Aff Prescribe Rational Height
section PID
variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
  {P : Submodule R A}

/-- Every map out of a cyclic module lifts along the pure quotient. -/
theorem lift_cyclic (hp : Principal P) (r : R)
    (g : (R ⧸ (Submodule.span R {r} : Submodule R R)) →ₗ[R] (A ⧸ P)) :
    ∃ s : (R ⧸ (Submodule.span R {r} : Submodule R R)) →ₗ[R] A, P.mkQ.comp s = g := by
  let N : Submodule R R := Submodule.span R {r}
  obtain ⟨v,hv⟩ := P.mkQ_surjective (g (N.mkQ 1))
  have zero : N.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
    (Submodule.subset_span (Set.mem_singleton r))
  have inside : r • v ∈ P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (r • v) = 0
    rw [map_smul,hv,← map_smul,← map_smul,smul_eq_mul,mul_one,zero,map_zero]
  obtain ⟨u,hu,e⟩ := hp r _ inside v rfl
  let l := LinearMap.toSpanSingleton R A (v-u)
  have kills : N ≤ LinearMap.ker l := by
    apply (Submodule.span_singleton_le_iff_mem r _).mpr
    change r • (v-u) = 0
    rw [smul_sub,e,sub_self]
  have eq : P.mkQ.comp l = g.comp N.mkQ := by
    apply LinearMap.ext_ring
    change P.mkQ ((1:R) • (v-u)) = g (N.mkQ 1)
    rw [one_smul,map_sub,hv,show P.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hu,
      sub_zero]
  refine ⟨N.liftQ l kills,LinearMap.ext fun x => ?_⟩
  obtain ⟨a,rfl⟩ := N.mkQ_surjective x
  exact DFunLike.congr_fun eq a

theorem quotient_section [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R (A ⧸ P)] (ht : Module.IsTorsion R (A ⧸ P)) (hp : Principal P) :
    ∃ s : (A ⧸ P) →ₗ[R] A, P.mkQ.comp s = LinearMap.id := by
  classical
  obtain ⟨ι,_,p,_,e,⟨E⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  let C (j : ι) := R ⧸ (Submodule.span R {p j ^ e j} : Submodule R R)
  let inc (j : ι) := DirectSum.lof R ι C j
  choose s hs using fun j : ι =>
    lift_cyclic hp (p j ^ e j) (E.symm.toLinearMap.comp (inc j))
  let l := DirectSum.toModule R ι A s
  have eq : P.mkQ.comp l = E.symm.toLinearMap := by
    apply DirectSum.linearMap_ext R
    intro j
    apply LinearMap.ext
    intro x
    change P.mkQ (DirectSum.toModule R ι A s (DirectSum.lof R ι C j x)) = _
    rw [DirectSum.toModule_lof]
    exact DFunLike.congr_fun (hs j) x
  refine ⟨l.comp E.toLinearMap,LinearMap.ext fun x => ?_⟩
  exact (DFunLike.congr_fun eq (E x)).trans (E.symm_apply_apply x)

theorem direct_summand [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A]
    (ht : Module.IsTorsion R A) (hp : Principal P) :
    ∃ W : Submodule R A, IsCompl P W := by
  have hq : Module.IsTorsion R (A ⧸ P) := by
    intro x
    obtain ⟨v,rfl⟩ := P.mkQ_surjective x
    obtain ⟨a,ha⟩ := @ht v
    exact ⟨a,by rw [Submonoid.smul_def,← map_smul,show a.val • v = 0 from ha,map_zero]⟩
  obtain ⟨s,hs⟩ := quotient_section hq hp
  have sec (x : A ⧸ P) : P.mkQ (s x) = x := DFunLike.congr_fun hs x
  let proj := (LinearMap.id : A →ₗ[R] A) - s.comp P.mkQ
  have lands (x : A) : proj x ∈ P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (x - s (P.mkQ x)) = 0
    rw [map_sub,sec,sub_self]
  let π := proj.codRestrict P lands
  refine ⟨LinearMap.ker π,LinearMap.isCompl_of_proj (f := π) ?_⟩
  intro x
  apply Subtype.ext
  change x.val - s (P.mkQ x.val) = x.val
  rw [show P.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero P).mpr x.property,
    map_zero,sub_zero]
end PID

attribute [local instance] pid

/-- Section 7.1, first sentence. The module hypotheses are the algebraic
inputs from the disk-exterior calculation. The conclusion supplies a complement. -/
theorem metabelian_splitting {B G V A : Type} [Group B] [Group G] [Group.FG B]
    [AddCommGroup V] [Module L V] [AddCommGroup A] [Module L A] [Module.Finite L A]
    {b : B} {m : G} {i : B →* G} {β : B →* Aff L V} {ρ : G →* Aff L A} {I : V →ₗ[L] A}
    (K : Meridian b) (M : Meridian m) (hb : i b = m)
    (hβ : Represents b t β) (hρ : Represents m t ρ)
    (hi : ρ.comp i = (linear I).comp β) (ht : Module.IsTorsion L A) (z : Vanishes i) :
    ∃ W : Submodule L A, IsCompl (LinearMap.range I) W :=
  direct_summand ht (rational_purity K M hb hβ hρ hi z)

end BK.V9
