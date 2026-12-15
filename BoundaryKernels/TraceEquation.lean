import BoundaryKernels.HalfSpace
import BoundaryKernels.SheetAtlas

/-! A second, independent definition of the subset whose complement
is being computed. Only coordinates and scalar predicates occur in
the definition of the removed set. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split
variable (c : Size) {O : Set E} (a : Cuff.Box (space O)) (D : Cap O)
def newCircle (x : E) (t : ℝ) :=
  x.1.2 = 0 ∧ addTop c ((x.1.1-2)^2) (x.2^2) t = 0
def bornSet (O : Set E) (x : E) (t : ℝ) := x ∉ O ∨ newCircle c x t
def saddleSet (x : E) (t : ℝ) :=
  (∃ p ∈ Cuff.tile, a.q p = x ∧ handle (p.1.1^2) (p.2^2) t = 0) ∨
  (x ∉ a.q '' Cuff.tile ∧ bornSet c O x 1)

def event (x : E) (t : ℝ) : Prop :=
  if t ≤ 1 then bornSet c O x t
  else if t ≤ 2 then bornSet c O x 1
  else if t ≤ 3 then saddleSet c a x (t-2)
  else saddleSet c a x 1

def removed : Set W := {p | 0 ≤ p.2 ∧
  (if p.2 ≤ 7 then event c a p.1 (min p.2 (7-p.2))
   else if p.2 ≤ 8 then p.1 ∉ O else (p.1,p.2-8) ∈ D.core)}
def outsideSet (B : Set W) := {p | 0 ≤ p.2 ∧ p ∉ B}

variable (w : Width) (h : Old O)
lemma eq₁ (x : E) (t : I) :
    (x,t) ∈ capOpen c w h ↔ ¬ bornSet c O x t := by
  obtain ⟨r,rfl⟩ := home.surjective x
  change localize (r,t) ∈ capOpen c w h ↔ _
  rw [birth_local,bornSet,not_or,not_not]
  change home r ∈ O ∧ ¬(r.1.2 = 0 ∧ addTop c (r.1.1^2) (r.2^2) t = 0) ↔
    home r ∈ O ∧ ¬(r.1.2 = 0 ∧ addTop c ((2+r.1.1-2)^2) (r.2^2) t = 0)
  rw [add_sub_cancel_left]
include h a in
lemma eq₂ (x : E) :
    x ∈ range (bridgeMark c w (O:=O)) ↔ ¬ bornSet c O x 1 := by
  have u := (slice₂ c w h a x (s:=1) (by norm_num)).symm.trans (slice₁ c w h a x 1)
  exact u.trans (eq₁ c w h x 1)
include h in
lemma eq₃ (e : Quiet a c w) (x : E) (t : I) :
    (x,t) ∈ saddleOpen c w a ↔ ¬ saddleSet c a x t := by
  by_cases g : x ∈ a.q '' Cuff.tile
  · obtain ⟨p,hp,rfl⟩ := g
    have v := (saddle_near c w a e p hp).self_of_nhds t
    rw [v,saddleSet]
    apply not_congr
    constructor
    · exact fun m => .inl ⟨p,hp,rfl,m.2⟩
    rintro (⟨r,_,k,l⟩|⟨n,_⟩)
    · have j := a.emb.injective k
      subst r;exact ⟨hp.2.1,l⟩
    exact False.elim (n (mem_image_of_mem _ hp))
  rw [unaltered c w h a e g,eq₁]
  apply not_congr
  refine ⟨fun k => .inr ⟨g,k⟩,?_⟩
  rintro (⟨r,hr,k,_⟩|⟨_,l⟩)
  · exact False.elim (g ⟨r,hr,k⟩)
  exact l
include h in
lemma eq₄ (e : Quiet a c w) (x : E) :
    x ∈ range (finishMark c w a) ↔ ¬ saddleSet c a x 1 := by
  have u := (slice₄ c w h a x (s:=2+((1:I):ℝ)) (by norm_num)).symm.trans (slice₃ c w h a x 1)
  exact u.trans (eq₃ c a w h e x 1)

lemma forward_eq (e : Quiet a c w) (x : E) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 4) :
    (x,t) ∈ screen c w h a ↔ ¬ event c a x t := by
  rw [event]
  split_ifs with u v y
  · let s : I := ⟨t,lo,u⟩
    exact (slice₁ c w h a x s).trans (eq₁ c w h x s)
  · exact (slice₂ c w h a x ⟨(not_le.mp u).le,v⟩).trans (eq₂ c a w h x)
  · let s : I := ⟨t-2,by linarith,by linarith⟩
    have d := (slice₃ c w h a x s).trans (eq₃ c a w h e x s)
    rwa [show 2+(s:ℝ) = t by change 2+(t-2) = t;ring] at d
  exact (slice₄ c w h a x ⟨(not_le.mp y).le,hi⟩).trans (eq₄ c a w h e x)

lemma middle_eq (e : Quiet a c w) (x : E) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 7) :
    (x,t) ∈ screen c w h a ↔ ¬ event c a x (min t (7-t)) := by
  rcases le_total t (7-t) with l|l
  · rw [min_eq_left l]
    exact forward_eq c a w h e x lo (by linarith)
  rw [min_eq_right l]
  rcases le_total t 4 with v|v
  · have j : 3 < 7-t ∨ 7-t = 3 := by
      rcases v.eq_or_lt with rfl|k <;> [right;left] <;> linarith
    have r := (slice₄ c w h a x (s:=t) ⟨by linarith,v⟩).trans (eq₄ c a w h e x)
    rcases j with j|j
    · rw [event,if_neg (by linarith : ¬7-t ≤ 1),if_neg (by linarith : ¬7-t ≤ 2),
        if_neg (not_le.mpr j)]
      exact r
    rw [j,event];norm_num;exact r
  have s := symmetry c w h a (p:=(x,7-t)) (by dsimp;linarith)
  rw [show reflect (x,7-t) = (x,t) by simp [reflect]] at s
  exact s.trans (forward_eq c a w h e x (by linarith) (by linarith))

theorem exact_complement (e : Quiet a c w) :
    exterior c w h a D = outsideSet (removed c a D) := by
  ext ⟨x,t⟩
  change (x,t) ∈ exterior c w h a D ↔ 0 ≤ t ∧ ¬ (0 ≤ t ∧
    (if t ≤ 7 then event c a x (min t (7-t)) else if t ≤ 8 then x ∉ O else (x,t-8) ∈ D.core))
  by_cases b : 0 ≤ t
  swap
  · have k : t ≤ 7 := by linarith
    rw [before_cap c w h a D (p:=(x,t)) k]
    exact iff_of_false (fun g => b (whole_time c w h a g).1) (fun g => b g.1)
  rw [and_iff_right b,and_iff_right b]
  split_ifs with j k
  · exact (before_cap c w h a D (p:=(x,t)) j).trans (middle_eq c a w h e x b j)
  · rw [not_not];exact cap_join c w h a D x ⟨by linarith,k⟩
  exact after_cap c w h a D x (by linarith)

end BK.Geo.Round
