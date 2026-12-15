import BoundaryKernels.SkinJoin

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (a : Cuff.Box (space O))
def mid : ℝ := 7/2
def flat (a : Cuff.Box (space O)) : Set W :=
  joined a ∪ {p | saddle ≤ p.2 ∧ p.2 ≤ mid ∧ p.1 ∉ a.B}
lemma expr {x : E} (g : ¬ Clear x) : ∃ v, panel v = x ∧ ‖v‖ ≤ 1 := by
  have e : x.1.2 = 0 := not_not.mp (fun k => g (.inl k))
  let z := (x.1.1-2,x.2)
  have h : panel z = x := Prod.ext (Prod.ext (show 2+(x.1.1-2) = x.1.1 by ring) e.symm) rfl
  exact ⟨_,h,not_lt.mp fun k => g (h ▸ (panel_clear _).mpr k)⟩
lemma start_iff (x : E) (t : ℝ) : (x,t) ∈ range (startPiece O) ↔
    x ∉ O ∧ 0 ≤ t ∧ t ≤ saddle := by
  constructor
  · rintro ⟨⟨r,s⟩,k⟩
    have l : r.val = x := congrArg (fun p : W => p.1) k
    have m : (5:ℝ)/2*s.val = t := congrArg (fun p : W => p.2) k
    subst x;subst t
    exact ⟨r.property,by linarith [s.2.1],by unfold saddle;linarith [s.2.2]⟩
  rintro ⟨m,k,l⟩
  unfold saddle at l
  exact ⟨(⟨x,m⟩,⟨2*t/5,by constructor <;> linarith⟩),Prod.ext rfl
    (show (5:ℝ)/2*(2*t/5) = t by ring)⟩
lemma born_iff (x : E) (t : ℝ) : (x,t) ∈ range born ↔ ¬Clear x ∧ t = 1/2 := by
  constructor
  · rintro ⟨p,k⟩
    have e : panel p.val = x := congrArg (fun q : W => q.1) k
    subst x
    rw [panel_clear]
    exact ⟨not_lt.mpr (small p),(congrArg (fun q : W => q.2) k).symm⟩
  rintro ⟨g,rfl⟩
  obtain ⟨y,rfl,v⟩ := expr g
  exact ⟨⟨y,(inside _).mpr v⟩,rfl⟩
lemma rise_iff (x : E) (t : ℝ) : (x,t) ∈ range rise ↔
    ¬Clear x ∧ ¬In x ∧ 1/2 ≤ t ∧ t ≤ saddle := by
  constructor
  · rintro ⟨⟨p,s⟩,k⟩
    have v : panel p.val = x := congrArg (fun q : W => q.1) k
    have m : 1/2+2*s.val = t := congrArg (fun q : W => q.2) k
    subst x;subst t
    rw [panel_clear,panel_middle,unit]
    exact ⟨lt_irrefl _,lt_irrefl _,by linarith [s.2.1],by unfold saddle;linarith [s.2.2]⟩
  rintro ⟨g,i,u,l⟩
  obtain ⟨y,rfl,v⟩ := expr g
  rw [panel_middle] at i
  unfold saddle at l
  exact ⟨(⟨y,(edge _).mpr (v.antisymm (not_lt.mp i))⟩,⟨(t-1/2)/2,by constructor <;> linarith⟩),
    Prod.ext rfl (show 1/2+2*((t-1/2)/2) = t by ring)⟩
lemma band_iff (x : E) (t : ℝ) : (x,t) ∈ range (ribbon a) ↔
    x ∈ a.q '' Cuff.tile ∧ t = saddle := by
  constructor
  · rintro ⟨⟨z,s⟩,k⟩
    have u : wing a z s = x := congrArg (fun q : W => q.1) k
    refine ⟨⟨point (2*s.val-1) z.val,⟨?_,rfl,z.property⟩,u⟩,
      (congrArg (fun q : W => q.2) k).symm⟩
    change -1 ≤ 2*s.val-1 ∧ 2*s.val-1 ≤ 1
    constructor <;> linarith [s.2.1,s.2.2]
  rintro ⟨⟨⟨⟨r,y⟩,z⟩,⟨⟨l,u⟩,e,h⟩,rfl⟩,rfl⟩
  change y = 0 at e
  subst y
  change -1 ≤ r at l
  change r ≤ 1 at u
  refine ⟨(⟨z,h⟩,⟨(r+1)/2,by constructor <;> linarith⟩),Prod.ext (congrArg a.q ?_) rfl⟩
  change point (2*((r+1)/2)-1) z = _
  rw [show 2*((r+1)/2)-1 = r by ring];rfl

lemma at_joint (x : E) : (x,saddle) ∈ joined a ↔ x ∉ a.Z := by
  simp only [joined,dish,mem_union,start_iff,band_iff,born_iff,rise_iff,
    Cuff.Box.Z,mem_diff,space,mem_setOf_eq,le_refl]
  have k : 1/2 ≤ saddle := by unfold saddle;norm_num
  have l : 0 ≤ saddle := by unfold saddle;norm_num
  have g : saddle ≠ 1/2 := by unfold saddle;norm_num
  tauto
lemma lower {x : E} {t : ℝ} (k : (x,t) ∈ joined a) : 0 ≤ t ∧ t ≤ saddle := by
  simp only [joined,dish,mem_union,start_iff,band_iff,born_iff,rise_iff,saddle] at k
  unfold saddle
  rcases k with ⟨_,v⟩|⟨_,v⟩|⟨_,v⟩|⟨_,_,v,w⟩
  · exact v
  all_goals constructor <;> linarith
lemma limits {x : E} {t : ℝ} (k : (x,t) ∈ flat a) : 0 ≤ t ∧ t ≤ mid := by
  rcases k with k|⟨j,l,_⟩
  · obtain ⟨s,v⟩ := lower a k
    exact ⟨s,v.trans (by norm_num [saddle,mid])⟩
  exact ⟨(show 0 ≤ saddle by norm_num [saddle]).trans j,l⟩

lemma at_birth (h : Old O) (x : E) (t : I) :
    (x,(t:ℝ)) ∈ flat a ↔ (x,t) ∉ Split.ext h := by
  rw [formula]
  have e : (t:ℝ) < saddle := by unfold saddle;linarith [t.2.2]
  have p := t.2.1
  simp only [flat,joined,dish,mem_union,start_iff,band_iff,born_iff,rise_iff,
    mem_setOf_eq,e.le,e.ne,not_le.mpr e,p,and_true,and_false,false_and,false_or,or_false]
  rcases lt_trichotomy (t:ℝ) (1/2) with k|k|k
  · have m := k.ne;have n := not_le.mpr k;tauto
  · rw [k];simp only [le_refl,lt_self_iff_false];tauto
  have m := k.ne';have n := k.le;have o := not_lt.mpr k.le;tauto

lemma between (x : E) {t : ℝ} (l : 1/2 < t) (r : t < saddle) :
    (x,t) ∈ flat a ↔ x ∉ space O := by
  have p : 0 ≤ t := by linarith
  simp only [flat,joined,dish,mem_union,start_iff,band_iff,born_iff,rise_iff,space,mem_setOf_eq,
    p,l.le,l.ne',r.le,r.ne,not_le.mpr r]
  tauto
lemma beyond (x : E) {t : ℝ} (l : saddle < t) (r : t ≤ mid) :
    (x,t) ∈ flat a ↔ x ∉ a.B := by
  have v : (x,t) ∉ joined a := fun k => not_le.mpr l (lower a k).2
  simp only [flat,mem_union,v,mem_setOf_eq,l.le,r,false_or,true_and]
lemma at_surgery (x : E) (t : I) :
    (x,2+(t:ℝ)) ∈ flat a ↔ (x,t) ∉ a.exterior := by
  change _ ↔ ¬(x ∈ a.Z ∨ ((t:ℝ) < 1/2 ∧ x ∈ space O) ∨ (1/2 < (t:ℝ) ∧ x ∈ a.B))
  have v : x ∈ a.Z → x ∈ space O := fun k => k.1
  have w : x ∈ a.Z → x ∈ a.B := fun k => .inl k
  rcases lt_trichotomy (t:ℝ) (1/2) with k|k|k
  · rw [between a x (by linarith [t.2.1]) (by unfold saddle;linarith)]
    have m := not_lt.mpr k.le;tauto
  · rw [k,show (2:ℝ)+1/2 = saddle by norm_num [saddle],flat,mem_union,at_joint]
    simp only [mem_setOf_eq,lt_self_iff_false]
    tauto
  rw [beyond a x (by unfold saddle;linarith) (by unfold mid;linarith [t.2.2])]
  have m := not_lt.mpr k.le;tauto

end BK.Geo.Skin
