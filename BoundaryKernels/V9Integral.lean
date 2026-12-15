import BoundaryKernels.V9Affine

/-! Integral purity of the boundary span. A nonzero class modulo a principal
multiple would give a finite affine test that cannot extend. -/
noncomputable section
namespace BK.V9
open Aff Prescribe
variable {B G : Type} [Group B] [Group G] {b : B} {m : G}
  {R U : Type} [CommRing R] [AddCommGroup U] [Module R U]
  {i : B →* G} {s : Rˣ} {α : G →* Aff R U}

def spanV (p : B →* Aff R U) : Submodule R U :=
  Submodule.span R (Set.range fun x => (p x).v)

theorem memV (p : B →* Aff R U) (x : B) : (p x).v ∈ spanV p :=
  Submodule.subset_span ⟨x,rfl⟩

theorem fg_span [Group.FG B] (p : B →* Aff R U) : Module.Finite R (spanV p) := by
  obtain ⟨t,ht⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG B))
  let T := Set.range fun x : ↥t => (p x).v
  apply Module.Finite.iff_fg.mpr
  refine Submodule.fg_def.mpr ⟨T,Set.finite_range _,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact memV p x
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ Submonoid.closure (t : Set B) := by rw [ht]; trivial
    change (p x).v ∈ Submodule.span R T
    induction hx using Submonoid.closure_induction with
    | mem a h => exact Submodule.subset_span ⟨⟨a,h⟩,rfl⟩
    | one => rw [map_one];exact Submodule.zero_mem _
    | mul a b _ _ ha hb =>
      rw [Aff.formula]
      exact Submodule.add_mem _ ha (Submodule.smul_mem _ _ hb)

def restrictV (p : B →* Aff R U) : B →* Aff R (spanV p) where
  toFun x := ⟨⟨(p x).v,memV p x⟩,(p x).u⟩
  map_one' := Aff.ext (Subtype.ext (congrArg Aff.v (map_one p))) (map_one (slope.comp p))
  map_mul' x y := Aff.ext (Subtype.ext (Aff.formula p x y)) (map_mul (slope.comp p) x y)

theorem determines {p : B →* Aff R U} {D : Type} [AddCommGroup D] [Module R D]
    {h : U →ₗ[R] D} {l : spanV p →ₗ[R] D}
    (e : ∀ x, h (p x).v = l (restrictV p x).v)
    (a : spanV p) : h a.val = l a := by
  obtain ⟨u,hu⟩ := a
  change h u = l ⟨u,hu⟩
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨x,rfl⟩ := hx; exact e x
  | zero => exact (map_zero h).trans (map_zero l).symm
  | add x y hx hy a b =>
    rw [map_add,a,b]
    exact (map_add l ⟨x,hx⟩ ⟨y,hy⟩).symm
  | smul a x hx ih =>
    rw [map_smul,ih]
    exact (map_smul l a ⟨x,hx⟩).symm

theorem factor_test [Group.FG B] (M : Meridian m) (hb : i b = m)
    (hα : Represents m s α) (z : Vanishes i) (S : Type) [CommRing S] [Algebra R S]
    [Finite S] {D : Type} [AddCommGroup D] [Module R D] [Module S D]
    [IsScalarTower R S D] [Finite D] (l : spanV (α.comp i) →ₗ[R] D) :
    ∃ h : U →ₗ[R] D, ∀ a : spanV (α.comp i), h a.val = l a := by
  let p := α.comp i
  let r := (linear l).comp (restrictV p)
  have hu (x : B) : (r x).u = (slope.comp α) (i x) := rfl
  have hr (x : B) (hx : i x = m) : r x = scale ((slope.comp α) m) := by
    apply Aff.ext
    · have zero : (restrictV p x).v = 0 := by
        apply Subtype.ext
        change (α (i x)).v = 0
        rw [hx,hα.1];rfl
      exact (congrArg l zero).trans (map_zero l)
    · rw [hu,hx];rfl
  have hk : i.ker ≤ r.ker := by
    intro x hx
    have one : p x = 1 := (congrArg α (show i x = 1 from hx)).trans (map_one α)
    have hit : restrictV p x = 1 :=
      Aff.ext (Subtype.ext (congrArg Aff.v one)) (show (p x).u = 1 by rw [one];rfl)
    exact (congrArg (linear l) hit).trans (map_one _)
  obtain ⟨q,hq,eq⟩ := extend S z M hb _ r (hr b hb) hu hk
  rw [MonoidHom.comp_apply,hα.1] at hq
  obtain ⟨h,he,_⟩ := hα.2 D q hq
  refine ⟨h,determines (p := p) ?_⟩
  intro x
  exact congrArg (fun f : G →* Aff R D => (f (i x)).v) he |>.trans
    (congrArg (fun f : B →* Aff R D => (f x).v) eq)

/-- Membership form of the equality of the intersection with fU and the
principal multiple of the boundary image. -/
def Principal (P : Submodule R U) : Prop :=
  ∀ (f : R) (x : U), x ∈ P → ∀ a : U, x = f • a → ∃ y ∈ P, x = f • y

theorem integral_purity [Group.FG B] [Algebra.FiniteType ℤ R]
    (M : Meridian m) (hb : i b = m) (hα : Represents m s α) (z : Vanishes i) :
    Principal (spanV (α.comp i)) := by
  let P := spanV (α.comp i)
  letI : Module.Finite R P := fg_span _
  intro f x hx a ha
  let u : P := ⟨x,hx⟩
  let N := LinearMap.range (f • (LinearMap.id : P →ₗ[R] P))
  by_cases hu : u ∈ N
  · obtain ⟨y,hy⟩ := hu
    exact ⟨y,y.property,congrArg Subtype.val hy.symm⟩
  exfalso
  have ne : N.mkQ u ≠ 0 := fun e => hu ((Submodule.Quotient.mk_eq_zero N).mp e)
  obtain ⟨J,finR,finC,out⟩ := finite_separation (R := R) ne
  let K := (J • ⊤ : Submodule R (P ⧸ N))
  let l := K.mkQ.comp N.mkQ
  obtain ⟨h,eq⟩ := factor_test M hb hα z (R ⧸ J) l
  obtain ⟨y,hy⟩ := (K.mkQ_surjective.comp N.mkQ_surjective) (h a)
  have fy : N.mkQ (f • y) = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr ⟨y,rfl⟩
  apply out
  apply (Submodule.Quotient.mk_eq_zero K).mp
  change l u = 0
  change l y = h a at hy
  rw [← eq u,show u.val = f • a from ha,map_smul,← hy,← map_smul]
  exact (congrArg K.mkQ fy).trans (map_zero _)

end BK.V9
