import BoundaryKernels.SkinLevels

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


open Split Round
variable {O : Set E} (h : Old O) (m : Design O)
def plus := {p : W | bornSet m.c O p.1 p.2}
def minus := {p : W | saddleSet m.c m.a p.1 p.2}
def movie := {p : W | event m.c m.a p.1 p.2}

lemma born_eq (x : E) {s t : ℝ} (k : u t = u s) :
    bornSet m.c O x t ↔ bornSet m.c O x s := by
  simp only [bornSet,newCircle,addTop,k]
lemma band_eq (x : E) {s t : ℝ} (k : u t = u s) :
    saddleSet m.c m.a x t ↔ saddleSet m.c m.a x s := by
  simp only [saddleSet,handle,k]

include h
lemma plus_eq (x : E) (t : ℝ) :
    (x,t) ∈ plus m ↔ (x,clip t) ∉ capOpen m.c m.w h := by
  rw [eq₁,not_not]
  exact born_eq m x (clip_u _).symm
lemma minus_eq (x : E) (t : ℝ) :
    (x,t) ∈ minus m ↔ (x,clip t) ∉ saddleOpen m.c m.w m.a := by
  rw [eq₃ _ _ _ h m.quiet,not_not]
  exact band_eq m x (clip_u _).symm
lemma match_ends (x : E) : bornSet m.c O x 1 ↔ saddleSet m.c m.a x 0 := by
  obtain ⟨y,rfl⟩ := (rimMap m.c m.w).surjective x
  have e := (seam m.c m.w h y).trans (entry m.c m.w m.a y).symm
  rw [eq₁,eq₃ _ _ _ h m.quiet] at e
  exact not_iff_not.mp e

omit h in
lemma evEarly (x : E) {t : ℝ} (k : t ≤ 2) : (x,t) ∈ movie m ↔ (x,t) ∈ plus m := by
  change event _ _ _ _ ↔ bornSet _ _ _ _
  rw [Round.event]
  split_ifs with e
  · exact Iff.rfl
  exact born_eq m x ((flat₁ (by norm_num)).trans (flat₁ (by linarith)).symm)

lemma evLate (x : E) {t : ℝ} (k : 1 < t) : (x,t) ∈ movie m ↔ (x,t-2) ∈ minus m := by
  change event _ _ _ _ ↔ saddleSet _ _ _ _
  rw [Round.event,if_neg (not_le.mpr k)]
  split_ifs with e a
  · rw [match_ends h m x]
    exact band_eq m x ((flat₀ (by norm_num)).trans (flat₀ (by linarith)).symm)
  · exact Iff.rfl
  exact band_eq m x ((flat₁ (by norm_num)).trans (flat₁ (by linarith)).symm)

def translate (v : ℝ) : W ≃ₜ W where
  toFun p := (p.1,p.2+v)
  invFun p := (p.1,p.2-v)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit h in
lemma rebase {S : Set W} (v : ℝ) {p : W}
    (g : RegularAt S (p.1,p.2-v)) :
    RegularAt {r : W | (r.1,r.2-v) ∈ S} p := by
  let q := translate v
  have a : ContDiff ℝ ∞ q := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have b : ContDiff ℝ ∞ q.symm := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have f : RegularAt {r : W | q.symm r ∈ S} (q (q.symm p)) :=
    transfer (p:=q.symm p) q a b (Eventually.of_forall fun r => by
      simp only [mem_setOf_eq,q.symm_apply_apply]) g
  rw [q.apply_symm_apply] at f
  exact f

theorem regular_movie (s : SmoothInput O) {p : W} (w : p ∈ movie m) :
    RegularAt (movie m) p := by
  obtain ⟨x,t⟩ := p
  obtain ⟨a,b⟩ := (charts h m).2.2.2 s x
  have n : ContinuousAt Prod.snd (x,t) := continuousAt_snd
  by_cases l : t < 2
  · have v := (evEarly m x l.le).mp w
    have z : RegularAt (plus m) (x,t) := a.elim (straight (plus_eq h m))
      (fun k => dynamic (plus_eq h m) k v)
    apply z.localize
    filter_upwards [n.eventually (gt_mem_nhds l)] with r k
    exact evEarly m r.1 (le_of_lt k)
  have j : 1 < t := by linarith
  have v := (evLate h m x j).mp w
  have z : RegularAt (minus m) (x,t-2) := by
    rcases b with k|k|⟨p,_,k⟩
    · exact straight (minus_eq h m) k
    · exact fixed (minus_eq h m) k v
    exact dynamic (minus_eq h m) k v
  apply (rebase (p:=(x,t)) 2 z).localize
  filter_upwards [n.eventually (lt_mem_nhds j)] with r k
  exact evLate h m r.1 k

end BK.Geo.Skin
