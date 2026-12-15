import BoundaryKernels.SkinSmooth

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


open Split Round
variable {O : Set E} (h : Old O) (m : Design O) (c : Cap O)
def Inside (S : Set W) := ∀ p ∈ S, 0 < p.2 → RegularAt S p

lemma floor_eq (x : E) {t : ℝ} (k : t ≤ 1/4) :
    (x,t) ∈ movie m ↔ x ∉ O :=
  (evEarly m x (show t ≤ 2 by linarith)).trans
    ((born_eq m x ((flat₀ k).trans (flat₀ (t:=0) (by norm_num)).symm)).trans
      ((evEarly m x (t:=0) (by norm_num)).symm.trans (ground m x)))

lemma roof_eq (x : E) {t : ℝ} (k : 3 ≤ t) :
    (x,t) ∈ movie m ↔ saddleSet m.c m.a x 1 := by
  change Round.event _ _ _ _ ↔ _
  rw [Round.event,if_neg (by linarith : ¬ t ≤ 1),if_neg (by linarith : ¬ t ≤ 2)]
  split_ifs with l
  · rw [show t-2=1 by linarith]
  exact Iff.rfl

lemma front (x : E) {t : ℝ} (u : 0 ≤ t) (v : t ≤ 4) :
    (x,t) ∈ removed m.c m.a c ↔ (x,t) ∈ movie m := by
  simp only [removed,mem_setOf_eq,and_iff_right u,if_pos (show t ≤ 7 by linarith)]
  by_cases a : t ≤ 7-t
  · rw [min_eq_left a];exact Iff.rfl
  rw [min_eq_right (not_le.mp a).le]
  exact (roof_eq m x (t:=7-t) (by linarith)).trans (roof_eq m x (by linarith)).symm

lemma back (x : E) {t : ℝ} (u : 3 ≤ t) (v : t ≤ 8) :
    (x,t) ∈ removed m.c m.a c ↔ (x,7-t) ∈ movie m := by
  simp only [removed,mem_setOf_eq,and_iff_right (show 0 ≤ t by linarith),if_pos v]
  split_ifs with e
  · by_cases a : 7-t ≤ t
    · rw [min_eq_right a];exact Iff.rfl
    rw [min_eq_left (not_le.mp a).le]
    exact (roof_eq m x (t:=t) u).trans (roof_eq m x (by linarith)).symm
  exact (floor_eq m x (by linarith)).symm

lemma bottom_collar (x : E) {t : ℝ} (u : 0 ≤ t) (v : t ≤ 1/4) :
    (x,t) ∈ removed m.c m.a c ↔ x ∉ O :=
  (front m c x u (by linarith)).trans (floor_eq m x v)

lemma far_back (j : c.Collared) :
    ∃ b : ℝ, 8 < b ∧ ∀ x t, 3 ≤ t → t ≤ b →
      ((x,t) ∈ removed m.c m.a c ↔ (x,7-t) ∈ movie m) := by
  obtain ⟨ε,a,r⟩ := j
  refine ⟨8+ε,by linarith,fun x t l k => ?_⟩
  by_cases d : t ≤ 8
  · exact back m c x l d
  rw [floor_eq m x (by linarith)]
  simp only [removed,mem_setOf_eq,and_iff_right (show 0 ≤ t by linarith),
    if_neg (show ¬t ≤ 7 by linarith),if_neg d]
  exact not_iff_not.mp (by rw [r x _ (by linarith) (by linarith),not_not])

lemma reverse_reg {S : Set W} {p : W} (k : RegularAt S (Round.reflect p)) :
    RegularAt {x | Round.reflect x ∈ S} p := by
  have f : ContDiff ℝ ∞ Round.reflect :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have j : RegularAt {x | Round.reflect x ∈ S} (Round.reflect (Round.reflect p)) :=
    transfer (p:=Round.reflect p) Round.reflect f f (Eventually.of_forall fun x => by
      simp only [mem_setOf_eq,inv_ref]) k
  rw [inv_ref] at j
  exact j

include h
theorem sealed_reg (s : SmoothInput O) (j : c.Collared) (a : Inside c.core) :
    Inside (removed m.c m.a c) := by
  intro p w l
  have n : ContinuousAt Prod.snd p := continuousAt_snd
  by_cases d : p.2 < 4
  · have z := regular_movie h m s ((front m c p.1 l.le d.le).mp w)
    apply z.localize
    filter_upwards [n.eventually (lt_mem_nhds l),n.eventually (gt_mem_nhds d)] with r g y
    exact front m c r.1 (le_of_lt g) (le_of_lt y)
  by_cases e : 8 < p.2
  · have f (x : W) (k : 8 < x.2) :
        x ∈ removed m.c m.a c ↔ (x.1,x.2-8) ∈ c.core := by
      simp only [removed,mem_setOf_eq,and_iff_right (show 0 ≤ x.2 by linarith),
        if_neg (show ¬x.2 ≤ 7 by linarith),if_neg (not_le.mpr k)]
    have z := a _ ((f _ e).mp w) (show 0 < p.2-8 by linarith)
    apply (rebase (p:=p) 8 z).localize
    filter_upwards [n.eventually (lt_mem_nhds e)] with r k
    exact f r k
  obtain ⟨b,k,u⟩ := far_back m c j
  have t : p.2 < b := by linarith
  have y : 3 < p.2 := by linarith
  have z := regular_movie h m s ((u p.1 _ y.le t.le).mp w)
  apply (reverse_reg (p:=p) z).localize
  filter_upwards [n.eventually (lt_mem_nhds y),n.eventually (gt_mem_nhds t)] with r g f
  exact u r.1 _ (le_of_lt g) (le_of_lt f)

theorem front_reg (s : SmoothInput O) (p : W) (w : p ∈ forward m)
    (u : 0 < p.2) (v : p.2 < mid) : RegularAt (forward m) p := by
  have n : ContinuousAt Prod.snd p := continuousAt_snd
  apply (regular_movie h m s (p:=p) w.2.2).localize
  filter_upwards [n.eventually (lt_mem_nhds u),n.eventually (gt_mem_nhds v)] with r k l
  exact ⟨fun a => a.2.2,fun a => ⟨le_of_lt k,le_of_lt l,a⟩⟩

end BK.Geo.Skin
