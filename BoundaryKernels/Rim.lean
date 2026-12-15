import BoundaryKernels.NormalPlane

/-!
Comparison on a common set-theoretic rim. A compact exterior can be a
strong deformation retract of a noncompact complement. The two spaces
need not be homeomorphic. Work over the same rim on both sides so that
the two kernels are literally subgroups of the same fundamental group.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
open Square
variable {B X Y Z W : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W] {J : Set W}

namespace Collar
variable (e : Collar B J) (x : B)

include e in
theorem path_connected [PathConnectedSpace B] : PathConnectedSpace J := by
  apply Wall.connected_by e.core e.ret
  intro a
  exact ⟨⟨⟨fun t => e.hom (t,a),by fun_prop⟩,e.start a,e.finish a⟩⟩

theorem blocked (i : C(↥J,X)) (F : Type) [Group F] :
    Blocked (induced (i.comp e.core) x) F ↔ Blocked (induced i (e.core x)) F := by
  have eq (a : Pi1 x) : induced (i.comp e.core) x a = induced i (e.core x) (e.equiv x a) :=
    induced_comp e.core i x a
  constructor
  · exact transport (e.equiv x) (MulEquiv.refl _) eq
  · apply transport (e.equiv x).symm (MulEquiv.refl _)
    intro a
    exact ((eq ((e.equiv x).symm a)).trans (congrArg (induced i (e.core x))
      ((e.equiv x).apply_symm_apply a))).symm

theorem kernels (i : C(↥J,X)) (k : C(↥J,Y))
    (h : (induced (k.comp e.core) x).ker = (induced (i.comp e.core) x).ker) :
    (induced k (e.core x)).ker = (induced i (e.core x)).ker := by
  ext t
  obtain ⟨a,rfl⟩ := (e.equiv x).surjective t
  have u : induced (i.comp e.core) x a = induced i (e.core x) (e.equiv x a) :=
    induced_comp e.core i x a
  have v : induced (k.comp e.core) x a = induced k (e.core x) (e.equiv x a) :=
    induced_comp e.core k x a
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← u,← v]
  change a ∈ (induced (k.comp e.core) x).ker ↔ a ∈ (induced (i.comp e.core) x).ker
  rw [h]

theorem lifts {i : C(B,X)} (k : C(↥J,Y)) (h : Over i (k.comp e.core))
    (t : HasKernel (induced i x)) : HasKernel (induced k (e.core x)) := by
  obtain ⟨a,ha,hne⟩ := t
  have hm : a ∈ (induced (k.comp e.core) x).ker := by
    rw [← (unchanged h x S3).1]
    exact ha
  refine ⟨e.equiv x a,(induced_comp e.core k x a).symm.trans hm,?_⟩
  exact fun h' => hne ((e.equiv x).injective (h'.trans (map_one _).symm))
end Collar

namespace Rim
variable {S D₀ D₁ : Set W}

/-- Literally the inclusion of the given rim in the set complement. -/
def arrow {D : Set W} (h : J = S ∩ Dᶜ) : C(↥J,Pair.Outside D) :=
  ⟨fun t => ⟨t.val,(show t.val ∈ S ∩ Dᶜ from h ▸ t.property).2⟩,continuous_subtype_val.subtype_mk _⟩

theorem models {D : Set W} (h : J = S ∩ Dᶜ) : Pair.Models S D (arrow h) := by
  subst J
  exact ⟨Homeomorph.refl _,over_refl _⟩

/-- Two comparison maps of exterior spaces can be obtained by taking
inclusion and a retraction fixing the compact core. -/
theorem compare {D : Set W} (h : J = S ∩ Dᶜ) (e : Collar B J) (i : C(B,X))
    (p : C(X,Pair.Outside D)) (q : C(Pair.Outside D,X))
    (hp : p.comp i = (arrow h).comp e.core) (hq : q.comp p = ContinuousMap.id X) :
    Over i ((arrow h).comp e.core) := by
  refine ⟨p,q,hp,?_⟩
  rw [← hp]
  change (q.comp p).comp i = i
  rw [hq]
  rfl

/-- Carry both parts of the obstruction through one and the same
deformation of the boundary. Independent homeomorphisms of the boundary
cores would not by themselves prove equality in the stated domain. -/
theorem transfer [PathConnectedSpace B] {i : C(B,X)} {k : C(B,Y)} {x : B}
    (v : Short.Verdict i k x) (n : HasKernel (induced i x))
    (h₀ : J = S ∩ D₀ᶜ) (h₁ : J = S ∩ D₁ᶜ) (e : Collar B J)
    (p : Over i ((arrow h₀).comp e.core)) (q : Over k ((arrow h₁).comp e.core)) :
    HasKernel (induced (arrow h₀) (e.core x)) ∧
    (induced (arrow h₁) (e.core x)).ker = (induced (arrow h₀) (e.core x)).ker ∧
    ¬ ∃ f : W ≃ₜ W, Pair.Carries S D₁ D₀ f := by
  letI := e.path_connected
  obtain ⟨a,b⟩ := unchanged p x S3
  obtain ⟨c,d⟩ := unchanged q x S3
  exact ⟨e.lifts x _ p n,e.kernels x _ _ (c.symm.trans (v.1.trans a)),
    Pair.exclude S D₁ ((e.blocked x _ S3).mp (d.mp v.2.1))
      (fun t => v.2.2.1 (b.mpr ((e.blocked x _ S3).mpr t))) (models h₁) (models h₀)⟩
end Rim

end BK.Geo.Grid

namespace BK.Geo.Grid
open Square
variable {B X Y T Z W : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace W] {J S D₀ D₁ : Set W}

/-- Apply the output of square_cover on a common punctured boundary after
two independent insertions. Both exterior comparisons use the same core. -/
theorem Result.on_rim [PathConnectedSpace B] {i : C(B,X)} {k : C(B,Y)} {x : B}
    (v : Result i k x) {l : C(B,T)} {r : C(B,Z)} (a : Replace i l) (b : Replace k r)
    (h₀ : J = S ∩ D₀ᶜ) (h₁ : J = S ∩ D₁ᶜ) (e : Collar B J)
    (p : Over l ((Rim.arrow h₀).comp e.core)) (q : Over r ((Rim.arrow h₁).comp e.core)) :
    HasKernel (induced (Rim.arrow h₀) (e.core x)) ∧
    (induced (Rim.arrow h₁) (e.core x)).ker = (induced (Rim.arrow h₀) (e.core x)).ker ∧
    ¬ ∃ f : W ≃ₜ W, Pair.Carries S D₁ D₀ f := by
  obtain ⟨n,_,d,_⟩ := v
  obtain ⟨u,hu⟩ := a.same x S3
  obtain ⟨w,hw⟩ := b.same x S3
  have no : ¬ Blocked (induced l x) S3 := fun t => d.2.2.1 (hu.mp t)
  have yes : Blocked (induced r x) S3 := hw.mpr d.2.1
  have verdict : Short.Verdict l r x :=
    ⟨w.trans (d.1.trans u.symm),yes,no,fun _ _ s _ _ m₁ m₀ => Pair.exclude s _ yes no m₁ m₀⟩
  apply Rim.transfer verdict _ h₀ h₁ e p q
  obtain ⟨t,ht,hne⟩ := n
  exact ⟨t,show t ∈ (induced l x).ker by rw [u]; exact ht,hne⟩

end BK.Geo.Grid
