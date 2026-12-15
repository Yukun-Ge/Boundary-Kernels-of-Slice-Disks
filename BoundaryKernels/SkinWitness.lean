import BoundaryKernels.SkinGraph
import BoundaryKernels.SkinPath
import BoundaryKernels.SkinMain

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Example
open Round Ball
def flip : E ≃ₜ E where
  toFun x := ((x.2,x.1.2),x.1.1)
  invFun x := ((x.2,x.1.2),x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma straight : SmoothInput openSet := by
  rintro ⟨⟨x,y⟩,z⟩ w
  have e := (not_not.mp w : y = 0 ∧ cored x z 0 = 1).2
  rw [cored,rise_zero,add_zero] at e
  by_cases k : x+1 ≠ 0
  · refine chart (Homeomorph.refl E) contDiff_id contDiff_id ((x,y),z) 1
      (fun a => 1-rise a) (contDiff_const.sub smooth_rise) k
      (show (x+1)^2 = 1-rise z by linarith) ?_
    refine Eventually.of_forall fun p => ?_
    simp only [Homeomorph.refl_apply,id_eq,openSet,mem_setOf_eq,not_not,cored,rise_zero,add_zero]
    exact and_congr_right fun _ => by constructor <;> intro m <;> linarith
  have a : x+1 = 0 := not_ne_iff.mp k
  have b : rise z = 1 := by rw [a] at e;linarith
  have l : 1/2 < z^2-1 := by
    apply lt_of_not_ge
    intro j
    have f := rm j
    rw [Round.on (r:=1/2) le_rfl] at f
    unfold rise at b
    linarith
  have g : ContDiff ℝ ∞ flip :=
    (contDiff_snd.prodMk contDiff_fst.snd).prodMk contDiff_fst.fst
  have q : z^2 = 2 := by rw [rise,Round.on l.le] at b;linarith
  refine chart flip g g ((z,y),x) 0 (fun t => 2-(t+1)^2)
    (contDiff_const.sub ((contDiff_id.add contDiff_const).pow 2))
    (show z+0 ≠ 0 by intro h;nlinarith)
    (show (z+0)^2 = 2-(x+1)^2 by rw [a];linarith) ?_
  have c : ContinuousAt (fun p : E => p.1.1^2-1) ((z,y),x) := by fun_prop
  filter_upwards [c.eventually (lt_mem_nhds l)] with p u
  have r : rise p.1.1 = p.1.1^2-1 := Round.on (le_of_lt u)
  change (¬¬ (p.1.2 = 0 ∧ cored p.2 p.1.1 0 = 1)) ↔
    p.1.2 = 0 ∧ (p.1.1+0)^2 = 2-(p.2+1)^2
  simp only [not_not,cored,rise_zero,add_zero,r]
  exact and_congr_right fun _ => by constructor <;> intro m <;> linarith

def input : Seed openSet :=
  ⟨cap,disk,⟨proper,straight,collar,inside_core⟩,pcD⟩

open Split Split.Ends Grid
attribute [local instance] pcO pcD
theorem test :
    ∃ (r : ℝ) (j : Fusion.Gap (space openSet) r) (b : Room openSet r)
      (A : Path (Split.o old j) (Split.far j)),
      ∀ w : Attach.Pre (Pi1 (anchorOld old j)),
        ∃ (m : Design openSet) (Z : Seed openSet),
          Round.Realizes old m cap j b A w ∧ Seed.Construction input Z m ∧
          Bijective (induced (foot openSet) (anchorOld old j)) ∧
          RegularDisk openSet Z.locus Z.disk := by
  obtain ⟨r,j,b,A,v⟩ := Ball.realization old
  refine ⟨r,j,b,A,fun w => ?_⟩
  obtain ⟨m,u⟩ := v w
  obtain ⟨Z,t,k,_⟩ := u input
  exact ⟨m,Z,t,k,common input _,Z.regular⟩
end Example

end BK.Geo.Skin
