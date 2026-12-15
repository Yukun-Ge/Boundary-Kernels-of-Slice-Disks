import BoundaryKernels

/-! Independent application. Feed the first cyclic height computation into
the new general detection theorem, without supplying a detecting target.
For the actual fold, restriction preserves the entire failure set. -/
noncomputable section
namespace CheckSquare
open BK BK.V9 BK.Square BK.Rational BK.Prescribe BK.Height
set_option maxHeartbeats 1600000
local notation "j" => inc Square.linear
local notation "i₁" => boundary Square.linear

/-- Precomposition by the surjective fold preserves the defect. -/
theorem on_fold (F : Type) [Group F] : defect j F = defect i₁ F := by
  classical
  let E := {q : T →* F | ¬ Extends j q}
  obtain ⟨a⟩ := prescribed_count old old_onto j (same_kernel Square.linear) E
    (fun q => (boundary_extension old old_onto j q).trans not_not.symm)
  let b : Failures j F ≃ ↥E :=
    { toFun := fun q => ⟨q.val,q.property.2⟩
      invFun := fun q => ⟨q.val,fun x hx => by
        have one : x = 1 := embedding Square.linear
          ((show j x = 1 from hx).trans (map_one j).symm)
        rw [one]
        exact q.val.ker.one_mem, q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr (b.trans a)

/-- The first word gives levels (1,0) on the inclusion. Use Section 7.1
on that inclusion, then transfer its detector to the boundary map.
The order bound also uses the independent small-group calculation. -/
theorem first_word_detected :
    Levels (up p 1 y) 1 0 ∧
    ∃ (F : Type) (_ : Group F) (_ : Finite F), derivedSeries F 2 = ⊥ ∧
      0 < defect i₁ F ∧ 6 ≤ Nat.card F := by
  letI := trefoil_fg
  obtain ⟨η,hη,e,levels⟩ := marked_first
  have h : Nonempty (Meridian (j μ)) := by
    let P (r : Attach.Pre T) := Nonempty (Meridian (Geo.Grid.old r μ))
    change P (Attach.raw Square.linear c μ)
    rw [← first_raw]
    exact Forward.meridian meridian (c false) (fun _ => 0) 1 1
  obtain ⟨M⟩ := h
  have compat : η.comp j = (Aff.linear (up p 1 y)).comp paint :=
    (MonoidHom.cancel_right old_onto).mp e
  obtain ⟨F,g,a,meta,pos⟩ := metabelian_detection meridian M (i := j) rfl
    model hη compat levels (by decide)
  rw [on_fold] at pos
  refine ⟨levels,F,g,a,meta,pos,le_of_not_gt ?_⟩
  intro smaller
  have ne : Nonempty (Failures i₁ F) := (Nat.card_pos_iff.mp pos).1
  exact Small.least6.2 F smaller ⟨ne.some.val,ne.some.property⟩

/-- Independently, the explicit S3 test attains the least order. -/
theorem sharp :
    Levels (up p 1 y) 1 0 ∧ derivedSeries S3 2 = ⊥ ∧
    defect i₁ S3 = 6 ∧ LeastOrder i₁ 6 := by
  have size : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin];rfl
  exact ⟨values 1,Small.meta (Or.inl size),defect3,Small.least6⟩

#check first_word_detected
#print axioms first_word_detected
#check sharp
#print axioms sharp
end CheckSquare
