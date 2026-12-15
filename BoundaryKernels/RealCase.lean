import BoundaryKernels.Geometric

/-! Non-vacuity. An explicit old open complement (the vertical axis removed),
with all path, gap, coordinate and attaching data constructed internally. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
def axisFree : Set E := {p | p.1.1 ≠ 0 ∨ p.1.2 ≠ 0}

lemma axisOld : Old axisFree := by
  refine ⟨(isOpen_ne_fun continuous_fst.fst continuous_const).union
    (isOpen_ne_fun continuous_fst.snd continuous_const),?_,?_⟩
  · filter_upwards with x
    change (x.1.1 ≠ 0 ∨ x.1.2 ≠ 0) ↔ x.1 ≠ (0,0)
    rw [Ne,Ne,Ne,Prod.ext_iff]
    tauto
  · intro x hx
    exact Or.inl (show x.1.1 ≠ 0 from ne_of_gt ((show (0:ℝ) < 1/2 by norm_num).trans hx))

instance axisPaths : PathConnectedSpace axisFree := by
  letI := (Normal.belt 1).connected
  let f : C(Normal.Outside 1,axisFree) :=
    ⟨fun p => ⟨(p.val.1,p.val.2 0),p.property⟩,by fun_prop⟩
  have h : Function.Surjective f := fun x =>
    ⟨⟨(x.val.1,fun _ => x.val.2),x.property⟩,rfl⟩
  exact h.pathConnectedSpace f.continuous

theorem all_words {O : Set E} [PathConnectedSpace O] (h : Old O)
    {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y)) :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (A : Path (o h j) (far j)),
      ∀ w : Attach.Pre (Pi1 (o h j)), ∃ a γ l r, Drawn h j a A γ l r w ∧
        Saddle (induced a.initial a.bottom) a.rel ∧
        Function.Surjective (induced (upper h a) a.top) ∧
        Computes h j a i (actual h j a A l r w) := by
  obtain ⟨d,j⟩ := Fusion.gap (straight h)
  letI := pc h
  exact ⟨d,j,PathConnectedSpace.somePath _ _,fun w => geometric h j _ w i⟩

theorem axis_example :
    ∃ (d : ℝ) (j : Fusion.Gap (space axisFree) d) (A : Path (o axisOld j) (far j)),
      ∀ w : Attach.Pre (Pi1 (o axisOld j)), ∃ a γ l r,
        Drawn axisOld j a A γ l r w ∧ Saddle (induced a.initial a.bottom) a.rel ∧
        Function.Surjective (induced (upper axisOld a) a.top) ∧
        Computes axisOld j a (ContinuousMap.id axisFree) (actual axisOld j a A l r w) :=
  all_words axisOld (ContinuousMap.id axisFree)
end BK.Geo.Split
