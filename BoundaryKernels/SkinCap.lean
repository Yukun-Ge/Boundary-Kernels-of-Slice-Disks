import BoundaryKernels.SkinPoles

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
variable {A : Set W} (b : Bool) {r : ℝ}

def capChart (k : ∀ p : W, ‖p‖ < r → send p ∉ turn '' A) : ↥(V b A r) ≃ₜ patch b r where
  toFun y := by
    have n := y.property.1
    have z : quad b (send (get y.val.val)) := by rw [send_get n];exact y.val.property.1
    exact ⟨get y.val.val,(exchange b (avoids n)).mp z,y.property.2⟩
  invFun x := by
    have n := above x.property.1.1
    refine ⟨⟨send x.val,(exchange b n).mpr x.property.1,k _ x.property.2⟩,?_,?_⟩
    · change -send x.val ≠ south
      rw [send,neg_neg];exact avoids n
    change ‖get (send x.val)‖ < r
    rw [back_get n];exact x.property.2
  left_inv y := Subtype.ext (Subtype.ext (send_get y.property.1))
  right_inv x := Subtype.ext (back_get (above x.property.1.1))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun y =>
      (get_near y.property.1).comp (f:=fun z : V b A r => z.val.val) (by fun_prop)
  continuous_invFun := by
    apply Continuous.subtype_mk;apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x =>
      (cont (above x.property.1.1)).neg.comp continuousAt_subtype_val

def capMeet (k : ∀ p : W, ‖p‖ < r → send p ∉ turn '' A) : ↥(omitPole b A ∩ V b A r) ≃ₜ hole b r where
  toFun y := by
    let x := capChart b k ⟨y.val,y.property.2⟩
    refine ⟨x.val,x.property,fun h => y.property.1 ?_⟩
    have z : send x.val = y.val.val := send_get y.property.2.1
    change y.val.val = south
    rw [←z,h,at_zero]
  invFun x := by
    let y := (capChart b k).symm ⟨x.val,x.property.1⟩
    exact ⟨y.val,fun h => x.property.2 ((pole (above x.property.1.1.1)).mp h),y.property⟩
  left_inv y := Subtype.ext (Subtype.ext (send_get y.property.2.1))
  right_inv x := Subtype.ext (back_get (above x.property.1.1.1))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun y =>
      (get_near y.property.2.1).comp (f:=fun z : ↥(omitPole b A ∩ V b A r) => z.val.val) (by fun_prop)
  continuous_invFun := by
    apply Continuous.subtype_mk;apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x =>
      (cont (above x.property.1.1.1)).neg.comp continuousAt_subtype_val

end Ball

end BK.Geo.Skin
