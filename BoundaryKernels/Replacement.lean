import BoundaryKernels.Descent

/-!
Use two actual open covers, one before and one after a local replacement.
The key input on the inserted side is a winding homomorphism. Neither a
topological retraction nor a marked fundamental group calculation of the
ambient complement is required.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
variable {X Y Z B T W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace W]

/-- An outside patch with a marked circular overlap and a meridian winding
on the plug. The mark refers to the explicit out-and-back path in the belt. -/
structure Insertion (Y X : Type) [TopologicalSpace Y] [TopologicalSpace X] where
  step : Step Y X
  conn : PathConnectedSpace step.V
  belt : Belt (↥(step.U ∩ step.V))
  wind : Pi1 (rhs step.U step.V belt.arcs.start.val) →* Multiplicative ℤ
  unit : wind (rightSeam belt.arcs.start.val belt.arcs.generator) = Multiplicative.ofAdd (1 : ℤ)

namespace Insertion
variable (p : Insertion Y X)
abbrev z := p.belt.arcs.start.val
abbrev m := p.belt.arcs.generator
abbrev arrow := p.step.arrow

theorem retraction :
    ∃ r : Pi1 p.z.val →* Pi1 (lhs p.step.U p.step.V p.z),
      r.comp (out p.z) = MonoidHom.id _ := by
  letI := p.step.old
  letI := p.conn
  letI := p.belt.connected
  let g := (mer (seam p.z p.m)).comp p.wind
  have e (a : Pi1 p.z) : seam p.z a = g (rightSeam p.z a) := by
    obtain ⟨k,rfl⟩ := p.belt.generated a
    rw [map_zpow,map_zpow,map_zpow]
    have h : g (rightSeam p.z p.m) = seam p.z p.m := by
      change seam p.z p.m ^ (p.wind (rightSeam p.z p.m)).toAdd = _
      rw [p.unit]
      exact zpow_one _
    rw [h]
  obtain ⟨r,h,_⟩ := gluing p.step.D p.z (MonoidHom.id _) g e
  exact ⟨r,h⟩

theorem split (x : Y) :
    ∃ r : Pi1 (p.arrow x) →* Pi1 x, r.comp (induced p.arrow x) = MonoidHom.id _ := by
  letI := p.step.old
  let c := p.step.collar
  let δ := PathConnectedSpace.somePath (c.core x) (lhs p.step.U p.step.V p.z)
  let a := c.source x p.z δ
  let b := c.target x p.z δ
  obtain ⟨r,h⟩ := p.retraction
  refine ⟨a.symm.toMonoidHom.comp (r.comp b.toMonoidHom),MonoidHom.ext fun t => ?_⟩
  change a.symm (r (b (induced c.arrow x t))) = t
  have eq : b (induced c.arrow x t) = out p.z (a t) := c.commute x p.z δ t
  have hr : r (out p.z (a t)) = a t := DFunLike.congr_fun h (a t)
  rw [eq,hr,a.symm_apply_apply]

theorem stable (i : C(B,Y)) (x : B) (F : Type) [Group F] :
    (induced (p.arrow.comp i) x).ker = (induced i x).ker ∧
      (Blocked (induced (p.arrow.comp i) x) F ↔ Blocked (induced i x) F) := by
  obtain ⟨r,hr⟩ := p.split (i x)
  have e : (induced p.arrow (i x)).comp (induced i x) = induced (p.arrow.comp i) x :=
    (MonoidHom.ext (induced_comp i p.arrow x)).symm
  have e' : r.comp (induced (p.arrow.comp i) x) = induced i x := by
    rw [← e,← MonoidHom.comp_assoc,hr,MonoidHom.id_comp]
  have hk := le_antisymm (restriction e' (induced i x)).1 (restriction e (induced i x)).1
  refine ⟨hk,?_⟩
  unfold Blocked
  rw [hk]
  exact exists_congr fun ρ => and_congr_right fun _ =>
    not_congr ⟨(restriction e ρ).2,(restriction e' ρ).2⟩

end Insertion

/-- Both disk exteriors arise from the same outside piece for this particular
replacement. Different disks can use completely unrelated outside spaces. -/
structure Replace (i : C(B,X)) (k : C(B,Z)) where
  exterior : Type
  topology : TopologicalSpace exterior
  boundary : @ContinuousMap B exterior _ topology
  before : @Insertion exterior X topology _
  after : @Insertion exterior Z topology _
  first : @ContinuousMap.comp B exterior X _ topology _ before.arrow boundary = i
  second : @ContinuousMap.comp B exterior Z _ topology _ after.arrow boundary = k

theorem Replace.same {i : C(B,X)} {k : C(B,Z)} (d : Replace i k) (x : B) (F : Type) [Group F] :
    (induced k x).ker = (induced i x).ker ∧
    (Blocked (induced k x) F ↔ Blocked (induced i x) F) := by
  obtain ⟨O,τ,j,p,q,rfl,rfl⟩ := d
  letI := τ
  obtain ⟨a,b⟩ := p.stable j x F
  obtain ⟨c,e⟩ := q.stable j x F
  exact ⟨c.trans a.symm,e.trans b.symm⟩

open Square
/-- The two new complements may be modeled by arbitrary topological pairs.
Their boundary parametrizations are used to compare kernels, but an ambient
homeomorphism need not preserve those parametrizations. -/
theorem local_theorem [PathConnectedSpace B] {i : C(B,X)} {k : C(B,Z)} {x : B}
    (v : Short.Verdict i k x) {l : C(B,Y)} {r : C(B,T)}
    (p : Replace i l) (q : Replace k r)
    (S D₀ D₁ : Set W) (h₀ : Pair.Models S D₀ l) (h₁ : Pair.Models S D₁ r) :
    (induced r x).ker = (induced l x).ker ∧
    ¬ ∃ f : W ≃ₜ W, Pair.Carries S D₁ D₀ f := by
  obtain ⟨a,b⟩ := p.same x S3
  obtain ⟨c,e⟩ := q.same x S3
  exact ⟨c.trans (v.1.trans a.symm),Pair.exclude S D₁ (e.mpr v.2.1)
    (fun h => v.2.2.1 (b.mp h)) h₁ h₀⟩

end BK.Geo.Grid

