import BoundaryKernels.FlatSaddle
import BoundaryKernels.PatchMove
import BoundaryKernels.GraphEvents

/-! A global ambient homeomorphism on the actual surgery product. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
variable (w : Width)
abbrev turn := slide (crease w) (neck w)

lemma out_x (p : P) (b : 2 ≤ X p) : turn w p = p := by
  have u : 1 ≤ bandSq p := le_max_of_le_left (by linarith)
  have v : 1 ≤ bandRd p := by
    unfold bandRd handle
    linarith [mul_nonneg (un (T p)) (rn (1-Z p))]
  exact fixed _ _ (.inl ((min_eq_left u).trans (min_eq_left v).symm))
lemma out_z (p : P) (b : 2 ≤ Z p) : turn w p = p := by
  have e : bandSq p = bandRd p := by
    rw [bandSq,max_eq_left ((min_le_left ..).trans (by linarith [xn p])),bandRd,handle,
      off (by linarith),mul_zero,add_zero]
  exact fixed _ _ (.inl (congrArg (min 1) e))
lemma supported (p : P) (h : p ∉ field w) : turn w p = p := by
  by_cases x : 2 ≤ X p
  · exact out_x w p x
  by_cases z : 2 ≤ Z p
  · exact out_z w p z
  by_cases y : w.val ≤ |Y p|
  · exact fixed _ _ (.inr (weight_out w y))
  apply False.elim
  apply h
  unfold X at x
  unfold Z at z
  exact ⟨⟨⟨⟨by nlinarith,by nlinarith⟩,abs_le.mp (not_le.mp y).le⟩,
    ⟨by nlinarith,by nlinarith⟩⟩,mem_univ _⟩
lemma start_fixed (x : E) : turn w (x,0) = (x,0) := by
  let p := (x,(0:I))
  have t : T p = 0 := rfl
  have e : bandSq p = bandRd p := by
    rw [bandSq,bandRd,handle,t,flat₀ (by norm_num),zero_mul,add_zero]
    exact max_eq_left ((min_le_right ..).trans (by linarith [xn p]))
  exact fixed _ _ (.inl (congrArg (min 1) e))

variable {O : Set E} (a : Box (space O))
def onBand : P ≃ₜ P := spread (opened a.emb) (turn w) (finite_field w) (supported w)
lemma local_move (p : P) : onBand w a (atChart a.q p) = atChart a.q (turn w p) :=
  spread_in _ _ _ _ _
lemma external {x : E} (h : x ∉ range a.q) (t : I) : onBand w a (x,t) = (x,t) := by
  apply spread_out
  rintro ⟨p,hp⟩
  exact h ⟨p.1,congrArg Prod.fst hp⟩

lemma based (x : E) : onBand w a (x,0) = (x,0) := by
  by_cases xq : x ∈ range a.q
  · obtain ⟨r,rfl⟩ := xq
    exact (local_move w a (r,0)).trans (congrArg (atChart a.q) (start_fixed w r))
  exact external w a xq 0
lemma end_level (x : E) : (onBand w a (x,1)).2 = 1 := by
  by_cases xq : x ∈ range a.q
  · obtain ⟨r,rfl⟩ := xq
    change (onBand w a (atChart a.q (r,1))).2 = 1
    rw [local_move]
    exact t1 _
  rw [external w a xq]
lemma end_level_back (x : E) : ((onBand w a).symm (x,1)).2 = 1 := by
  by_cases xq : x ∈ range a.q
  · obtain ⟨r,rfl⟩ := xq
    have e : (onBand w a).symm (atChart a.q (r,1)) = atChart a.q ((turn w).symm (r,1)) := by
      apply (onBand w a).injective
      rw [Homeomorph.apply_symm_apply,local_move,Homeomorph.apply_symm_apply]
    exact (congrArg Prod.snd e).trans (t1 _)
  have k := (onBand w a).symm_apply_eq.mpr (external w a xq 1).symm
  exact congrArg Prod.snd k

def bandEnd : E ≃ₜ E where
  toFun x := (onBand w a (x,1)).1
  invFun x := ((onBand w a).symm (x,1)).1
  left_inv x := by
    have e : ((onBand w a (x,1)).1,(1:I)) = onBand w a (x,1) :=
      Prod.ext rfl (end_level w a x).symm
    dsimp only
    rw [e,Homeomorph.symm_apply_apply]
  right_inv x := by
    have e : (((onBand w a).symm (x,1)).1,(1:I)) = (onBand w a).symm (x,1) :=
      Prod.ext rfl (end_level_back w a x).symm
    dsimp only
    rw [e,Homeomorph.apply_symm_apply]
  continuous_toFun := ((onBand w a).continuous.comp (continuous_id.prodMk continuous_const)).fst
  continuous_invFun := ((onBand w a).symm.continuous.comp (continuous_id.prodMk continuous_const)).fst

lemma band_top (x : E) : onBand w a (x,1) = (bandEnd w a x,1) := Prod.ext rfl (end_level w a x)
end BK.Geo.Round
