import BoundaryKernels.V9Transfer
import BoundaryKernels.Defect

/-! Section 7.1. A positive height difference forces a finite metabelian
detector. Existence of a least order is a separate consequence. -/
noncomputable section
namespace BK.V9
open Aff Prescribe Rational Height
variable {B G V A : Type} [Group B] [Group G] [AddCommGroup V] [Module L V]
  [AddCommGroup A] [Module L A] {b : B} {m : G} {i : B →* G}
  {β : B →* Aff L V} {ρ : G →* Aff L A} {I : V →ₗ[L] A}

theorem rational_purity [Group.FG B] (K : Meridian b) (M : Meridian m) (hb : i b = m)
    (hβ : Represents b t β) (hρ : Represents m t ρ)
    (hi : ρ.comp i = (linear I).comp β) (z : Vanishes i) :
    Principal (LinearMap.range I) := by
  letI := finite_type
  letI := localization
  let α := universal M variableT
  have hα : Represents m variableT α := represents M variableT
  have hp := integral_purity M hb hα z
  obtain ⟨θ,eq,reflects⟩ := compare_models integers (fun r => r.property) maps_t M hα hρ
  have hit (x : B) : θ (α (i x)).v = I (β x).v :=
    (eq (i x)).trans (congrArg (fun f : B →* Aff L A => (f x).v) hi)
  apply transfer clear_scalar hp θ reflects
  · have le : spanV (α.comp i) ≤ ((LinearMap.range I).restrictScalars ZL).comap θ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact ⟨(β x).v,(hit x).symm⟩
    exact fun _ h => le h
  · rintro _ ⟨v,rfl⟩
    obtain ⟨d,hd,x,_,e⟩ := clearing K hβ v
    refine ⟨d,hd,(α (i x)).v,memV (α.comp i) x,?_⟩
    rw [hit,← e,map_smul]
  · intro a
    obtain ⟨e,he,y,_,h⟩ := clearing M hρ a
    exact ⟨e,he,(α y).v,(eq y).trans h.symm⟩

theorem equal_heights {h l : ℕ} (H : Levels I h l) (p : Principal (LinearMap.range I)) : h = l := by
  apply le_antisymm _ H.le
  by_cases hh : 0 < h
  · obtain ⟨q,hq,x,hx,zero,a,eq⟩ := (H.ambient h hh).mpr le_rfl
    obtain ⟨_,⟨v,rfl⟩,ev⟩ := p (q^h) (I x) ⟨x,rfl⟩ a eq
    exact (H.inside h hh).mp ⟨q,hq,x,hx,zero,v,ev⟩
  omega

def Detected (i : B →* G) : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : Finite F), derivedSeries F 2 = ⊥ ∧ 0 < defect i F

theorem metabelian_detection [Group.FG B] (K : Meridian b) (M : Meridian m) (hb : i b = m)
    (hβ : Represents b t β) (hρ : Represents m t ρ)
    (hi : ρ.comp i = (linear I).comp β) {h l : ℕ} (H : Levels I h l)
    (pos : 0 < h - l) : Detected i := by
  by_contra nd
  have z : Vanishes i := fun F g a meta =>
    Nat.eq_zero_of_not_pos (fun e => nd ⟨F,g,a,meta,e⟩)
  have := equal_heights H (rational_purity K M hb hβ hρ hi z)
  omega

theorem finite_order (d : Detected i) : ∃ n, LeastOrder i n := by
  classical
  let test (n : ℕ) := ∃ (T : Type) (_ : Group T) (_ : Finite T), Nat.card T = n ∧ Blocked i T
  obtain ⟨F,g,a,_,pos⟩ := d
  have ne : Nonempty (Failures i F) := Nat.card_pos_iff.mp pos |>.1
  obtain ⟨p,hp⟩ := ne.some
  have ex : ∃ n, test n := ⟨Nat.card F,F,g,a,rfl,p,hp⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun T g a lt e =>
    Nat.find_min ex lt ⟨T,g,a,rfl,e⟩⟩

/-- Both arrows of the displayed implication, with the least order taken over
all finite groups. No torsion or finite-generation hypothesis on A is needed here. -/
theorem height_to_finite [Group.FG B] (K : Meridian b) (M : Meridian m) (hb : i b = m)
    (hβ : Represents b t β) (hρ : Represents m t ρ)
    (hi : ρ.comp i = (linear I).comp β) {h l : ℕ} (H : Levels I h l)
    (pos : 0 < h - l) : Detected i ∧ ∃ n, LeastOrder i n := by
  have d := metabelian_detection K M hb hβ hρ hi H pos
  exact ⟨d,finite_order d⟩

end BK.V9
