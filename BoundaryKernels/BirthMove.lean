import BoundaryKernels.FlatBirth
import BoundaryKernels.PatchMove
import BoundaryKernels.GraphEvents

/-! The birth slide in physical coordinates. At its outgoing level the
change is confined to arbitrarily small neighborhoods of the four corners. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split
def home : E ≃ₜ E where
  toFun := Timing.place
  invFun p := ((p.1.1-2,p.1.2),p.2)
  left_inv p := by simp [Timing.place]
  right_inv p := by simp [Timing.place]
  continuous_toFun := by unfold Timing.place;fun_prop
  continuous_invFun := by fun_prop

def localize := home.prodCongr (Homeomorph.refl I)
variable (c : Size) (w : Width)
abbrev raise := slide (square c w) (bowl c w)
def lift : P ≃ₜ P := (localize.symm.trans (raise c w)).trans localize
lemma lifted (p : P) : lift c w (localize p) = localize (raise c w p) := by simp [lift]

lemma barrier (p : P) :
    max (lip c (X p)) (lip c (Z p)) - 1 ≤ birthRd c p := by
  have e := mul_nonneg (sub_nonneg.mpr (ut (T p))) (show 0 ≤ 1+X p+Z p by linarith [xn p,zn p])
  unfold birthRd addTop
  have m := max_le (le_add_of_nonneg_right (ln c (Z p))) (le_add_of_nonneg_left (ln c (X p)))
  linarith
lemma stop (p : P) (e : 2 ≤ lip c (X p) ∨ 2 ≤ lip c (Z p)) : raise c w p = p := by
  apply fixed
  have m := le_max_iff.mpr e
  have u : 1 ≤ birthSq c p := le_max_of_le_left (by linarith)
  have v : 1 ≤ birthRd c p := by linarith [barrier c p]
  exact .inl ((min_eq_left u).trans (min_eq_left v).symm)

lemma outside (p : P) (k : 3/2 ≤ X p ∨ 3/2 ≤ Z p) : raise c w p = p :=
  stop c w p (k.imp (lip_big c) (lip_big c))
lemma lower_fixed (r : E) : lift c w (r,0) = (r,0) := by
  obtain ⟨a,rfl⟩ := home.surjective r
  rw [show (home a,(0:I)) = localize (a,0) from rfl,lifted]
  suffices raise c w (a,0) = (a,0) by rw [this]
  let p := (a,(0:I))
  have e : u (T p) = 0 := flat₀ (by change (0:ℝ) ≤ 1/4;norm_num)
  have n : 1 ≤ birthSq c p := le_max_of_le_right (by rw [e];norm_num)
  have h : 1 ≤ birthRd c p := by
    rw [birthRd,addTop,e]
    linarith [xn p,zn p,ln c (X p),ln c (Z p)]
  exact fixed _ _ (.inl ((min_eq_left n).trans (min_eq_left h).symm))

lemma far (p : P) (h : ¬Side p.1) : lift c w p = p := by
  obtain ⟨q,rfl⟩ := localize.surjective p
  change ¬ (1:ℝ)/2 < 2+q.1.1.1 at h
  rw [lifted,outside c w q (.inl ?_)]
  change 3/2 ≤ q.1.1.1^2
  nlinarith [not_lt.mp h]

def rimMap : E ≃ₜ E where
  toFun x := (lift c w (x,1)).1
  invFun x := ((lift c w).symm (x,1)).1
  left_inv x := by
    have e : (lift c w (x,1)).2 = 1 := t1 _
    have k : ((lift c w (x,1)).1,(1:I)) = lift c w (x,1) := Prod.ext rfl e.symm
    dsimp only
    rw [k,Homeomorph.symm_apply_apply]
  right_inv x := by
    have e : ((lift c w).symm (x,1)).2 = 1 := t1 _
    have k : (((lift c w).symm (x,1)).1,(1:I)) = (lift c w).symm (x,1) := Prod.ext rfl e.symm
    dsimp only
    rw [k,Homeomorph.apply_symm_apply]
  continuous_toFun := ((lift c w).continuous.comp (continuous_id.prodMk continuous_const)).fst
  continuous_invFun := ((lift c w).symm.continuous.comp (continuous_id.prodMk continuous_const)).fst

lemma at_top (r : E) : lift c w (r,1) = (rimMap c w r,1) := Prod.ext rfl (t1 _)
lemma corner (p : P) (t : T p = 1) (h : X p ≤ c.a ∨ Z p ≤ c.a) : raise c w p = p := by
  have e : u (T p) = 2 := by rw [t]; exact flat₁ (by norm_num)
  apply fixed
  left
  change min 1 (birthSq c p) = min 1 (birthRd c p)
  rw [birthSq,birthRd,addTop,e]
  rcases h with k|k
  · rw [lip_off c k,max_eq_right (ln c _),max_eq_left (by linarith [ln c (Z p)])]
    ring_nf
  rw [lip_off c k,max_eq_left (ln c _),max_eq_left (by linarith [ln c (X p)])]
  ring_nf
end BK.Geo.Round
