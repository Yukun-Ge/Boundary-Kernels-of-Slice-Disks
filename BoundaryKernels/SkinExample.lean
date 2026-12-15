import BoundaryKernels.SkinData

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Example
open Round
/-- A flattened oval, its complement and the upper half of the corresponding ovaloid. -/
def rise (z : ℝ) := ramp (z^2-1)
def cored (x z t : ℝ) := (x+1)^2 + rise z + rise t
def openSet : Set E := {x | ¬ (x.1.2 = 0 ∧ cored x.1.1 x.2 0 = 1)}
def core : Set W := {x | 0 ≤ x.2 ∧ x.1.1.2 = 0 ∧ cored x.1.1.1 x.1.2 x.2 = 1}

lemma smooth_rise : ContDiff ℝ ∞ rise := ramps.comp ((contDiff_id.pow 2).sub contDiff_const)
lemma small_rise {z : ℝ} (h : z^2 ≤ 1) : rise z = 0 := off (by linarith)
@[simp] lemma rise_zero : rise 0 = 0 := small_rise (by norm_num)
lemma rises (z : ℝ) : 0 ≤ rise z := rn _
lemma big {z : ℝ} (h : 4 ≤ z^2) : 1 < rise z := by
  rw [rise,Round.on (by linarith)];linarith

def cap : Cap openSet where
  core := core
  trace x := by simp [core,openSet]
lemma collar : cap.Collared := by
  refine ⟨1,one_pos,fun x t l k => ?_⟩
  simp [cap,core,openSet,l,cored,small_rise (show t^2 ≤ 1 by nlinarith)]

lemma old : Split.Old openSet := by
  have c := smooth_rise.continuous
  refine ⟨?_,?_,?_⟩
  · have z : IsClosed {x : E | x.1.2 = 0 ∧ cored x.1.1 x.2 0 = 1} := (isClosed_eq continuous_fst.snd continuous_const).inter
      (isClosed_eq ((((continuous_fst.fst.add continuous_const).pow 2).add
        (c.comp continuous_snd)).add continuous_const) continuous_const)
    exact z.isOpen_compl
  · have n : ContinuousAt (fun x : E => x.2^2) (Fusion.line 0) := by fun_prop
    have b : ContinuousAt (fun x : E => x.1.1) (Fusion.line 0) := by fun_prop
    filter_upwards [n.eventually (gt_mem_nhds (by norm_num [Fusion.line] :
      (Fusion.line 0).2^2 < 1)),b.eventually (lt_mem_nhds (by norm_num [Fusion.line] :
      -1 < (Fusion.line 0).1.1))] with p d e
    have j : p.2^2 ≤ 1 := le_of_lt d
    have l : -1 < p.1.1 := e
    change (¬ (p.1.2 = 0 ∧ cored p.1.1 p.2 0 = 1)) ↔ p.1 ≠ (0,0)
    simp only [cored,small_rise j,rise_zero,add_zero,ne_eq,Prod.ext_iff]
    constructor
    · rintro u ⟨f,g⟩
      exact u ⟨g,by rw [f];norm_num⟩
    rintro u ⟨f,g⟩
    exact u ⟨by nlinarith,f⟩
  intro x s
  rintro ⟨_,k⟩
  unfold Split.Side at s
  unfold cored at k
  nlinarith [rises x.2,rises 0]

def form (v : U) := cored v.1.1 v.1.2 v.2 - 1
lemma fd : ContDiff ℝ ∞ form :=
  (((((contDiff_fst.fst.add contDiff_const).pow 2).add
    (smooth_rise.comp contDiff_fst.snd)).add (smooth_rise.comp contDiff_snd)).sub contDiff_const)
lemma rd (z : ℝ) : HasDerivAt rise (deriv ramp (z^2-1)*(2*z)) z :=
  ((ramps.differentiable (by simp) _).hasDerivAt).comp z ((diff2 z).sub_const 1)
lemma rise_crit {z : ℝ} (e : deriv ramp (z^2-1)*(2*z) = 0) : rise z = 0 := by
  by_cases k : z^2 ≤ 1
  · exact small_rise k
  have u := (mul_eq_zero.mp e).resolve_left (dr (by linarith)).ne'
  nlinarith

lemma form_regular (x z t : ℝ) (w : cored x z t = 1) :
    fderiv ℝ form ((x,z),t) ≠ 0 := by
  intro e
  have h : HasFDerivAt form (0:U →L[ℝ] ℝ) ((x,z),t) :=
    e ▸ (fd.differentiable (by simp) _).hasFDerivAt
  have a := h.comp_hasDerivAt (f:=fun s => ((s,z),t)) x
    (((hasDerivAt_id' x).prodMk (hasDerivAt_const _ z)).prodMk (hasDerivAt_const _ t))
  have b := h.comp_hasDerivAt (f:=fun s => ((x,s),t)) z
    (((hasDerivAt_const _ x).prodMk (hasDerivAt_id' z)).prodMk (hasDerivAt_const _ t))
  have c := h.comp_hasDerivAt (f:=fun s => ((x,z),s)) t
    ((hasDerivAt_const _ (x,z)).prodMk (hasDerivAt_id' t))
  have l := (((((diff2 (x+1)).comp (h:=fun v : ℝ => v+1) x ((hasDerivAt_id' x).add_const 1)).add_const
    (rise z)).add_const (rise t)).sub_const 1).unique a
  have g := (((rd z).const_add ((x+1)^2)).add_const (rise t) |>.sub_const 1).unique b
  have j := (((rd t).const_add ((x+1)^2+rise z)).sub_const 1).unique c
  simp only [ContinuousLinearMap.zero_apply,mul_one] at l g j
  rw [cored,rise_crit g,rise_crit j] at w
  nlinarith

lemma inside_core : Inside cap.core := by
  intro p w k
  have e := paired fd p (form_regular _ _ _ w.2.2)
  apply e.localize
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds k)] with y v
  change (0 ≤ y.2 ∧ y.1.1.2 = 0 ∧ cored _ _ _ = 1) ↔
    (y.1.1.2 = 0 ∧ cored y.1.1.1 y.1.2 y.2 - 1 = 0)
  rw [and_iff_right (le_of_lt v),sub_eq_zero]
end Example

end BK.Geo.Skin
