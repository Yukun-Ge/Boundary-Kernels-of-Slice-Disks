import BoundaryKernels.SkinGlue

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

/- Extending a slab homeomorphism by its two end maps. -/
abbrev P := E × I
structure Door where
  m : P ≃ₜ P
  top : E ≃ₜ E
  bot : ∀ x, m (x,0) = (x,0)
  tip : ∀ x, m (x,1) = (top x,1)

namespace Door
variable (b : Door) (s : ℝ)
def rev : Door where
  m := b.m.symm
  top := b.top.symm
  bot x := b.m.symm_apply_eq.mpr (b.bot x).symm
  tip x := b.m.symm_apply_eq.mpr (by change (x,1) = b.m (b.top.symm x,1);rw [b.tip,b.top.apply_symm_apply])

def pick (s t : ℝ) := projIcc 0 1 zero_le_one (t-s)
def act (x : W) : W :=
  let t := pick s x.2
  let u := b.m (x.1,t)
  (u.1,x.2-t.val+u.2.val)
lemma cont : Continuous (b.act s) := by
  have g : Continuous (fun x : W => pick s x.2) := by
    unfold pick projIcc;exact Continuous.subtype_mk (by fun_prop) _
  have h := b.m.continuous.comp (continuous_fst.prodMk g)
  exact h.fst.prodMk ((continuous_snd.sub (continuous_subtype_val.comp g)).add
    (continuous_subtype_val.comp h.snd))
lemma before (x : E) {t : ℝ} (v : t ≤ s) : b.act s (x,t) = (x,t) := by
  have e : pick s t = 0 := projIcc_of_le_left zero_le_one (sub_nonpos.mpr v)
  simp [act,e,b.bot]
lemma after (x : E) {t : ℝ} (v : s+1 ≤ t) : b.act s (x,t) = (b.top x,t) := by
  have e : pick s t = 1 := projIcc_of_right_le zero_le_one (by linarith : 1 ≤ t-s)
  simp [act,e,b.tip]
def shift (s : ℝ) (p : P) : W := (p.1,s+p.2.val)
lemma within (p : P) : b.act s (shift s p) = shift s (b.m p) := by
  have e : pick s (s+p.2.val) = p.2 := by
    unfold pick
    rw [add_sub_cancel_left,projIcc_val]
  simp only [shift,act,e,Prod.mk.eta,add_sub_cancel_right]

lemma undo (x : W) : b.rev.act s (b.act s x) = x := by
  obtain ⟨x,t⟩ := x
  by_cases h : t ≤ s
  · rw [b.before s x h,b.rev.before s x h]
  by_cases k : s+1 ≤ t
  · rw [b.after s x k,b.rev.after s _ k]
    simp [rev]
  let p : P := (x,⟨t-s,by constructor <;> linarith⟩)
  have e : (x,t) = shift s p := Prod.ext rfl (show t = s+(t-s) by ring)
  rw [e,b.within,b.rev.within]
  simp [rev]

def map : W ≃ₜ W where
  toFun := b.act s
  invFun := b.rev.act s
  left_inv := b.undo s
  right_inv := b.rev.undo s
  continuous_toFun := b.cont s
  continuous_invFun := b.rev.cont s

end Door

end BK.Geo.Skin
