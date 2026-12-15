import BoundaryKernels.SkinReturn

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (m : Round.Design O)
lemma at_seven (x : E) : (x,7) ∈ doubled m ↔ x ∉ O := by
  rw [double_eq];norm_num [ground]
lemma zero_added (x : E) : (x,0) ∈ added m ↔ x ∉ O := by
  rw [added,mem_union,at_zero,collar_range];norm_num
lemma upper_added (x : E) : (x,8) ∈ added m ↔ x ∉ O := by
  rw [added,mem_union,double_eq,collar_range];norm_num

lemma line_final {f : C(Knot O × I,W)} (i : Injective f)
    (r : range f = added m) (u : ∀ x, f (x,1) = (x.val,8))
    (p : Knot O × I) : (f p).2 = 8 ↔ p.2 = 1 := by
  constructor
  · intro k
    have v : (f p).1 ∉ O := (bounds m _ (r ▸ mem_range_self (f:=f) p)).2.2 k
    let z : Knot O := ⟨_,v⟩
    have g := i ((u z).trans (Prod.ext rfl k.symm))
    have e := congrArg Prod.snd g
    exact e.symm
  rintro e
  have j : p = (p.1,1) := Prod.ext rfl e
  rw [j,u]

theorem full [CompactSpace (Knot O)] (h : Old O) (b : Feet m.a) :
    ∃ f : C(Knot O × I,W), Injective f ∧ range f = added m ∧
      (∀ x, f (x,0) = (x.val,0)) ∧ (∀ x, f (x,1) = (x.val,8)) := by
  obtain ⟨f,i,r,l,t⟩ := annulus h m b
  have k (p : Knot O × I) : (f p).2 ≤ mid :=
    (show f p ∈ forward m by rw [←r];exact mem_range_self _).2.1
  have q (p : Knot O × I) : mid ≤ (reflect f p).2 := by
    change mid ≤ 7-(f (reverse p)).2
    have j := k (reverse p)
    unfold mid at *
    linarith
  have eq (x : Knot O) : f (x,1) = reflect f (x,0) := by
    change _ = Round.reflect (f (x,σ (0:I)))
    rw [unitInterval.symm_zero]
    have g : (f (x,1)).2 = 7/2 := (t _).mpr rfl
    exact Prod.ext rfl (show (f (x,1)).2 = 7-(f (x,1)).2 by linarith)
  obtain ⟨g,j,s,z,v⟩ := chain i (ref_i i) k q (fun p => (t p).mp) eq
  have gg : range (reflect f) = Round.reflect '' range f := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,mem_range_self (reverse x),rfl⟩
    rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,reversed f x⟩
  have gr : range g = doubled m := by rw [s,gg,r];rfl
  have last (x : Knot O) : g (x,1) = (x.val,7) := by
    rw [v]
    change Round.reflect (f (x,σ (1:I))) = _
    rw [unitInterval.symm_one,l];simp [Round.reflect]
  have low (p : Knot O × I) : (g p).2 ≤ 7 :=
    (ends m _ (gr ▸ mem_range_self (f:=g) p)).2
  have cut (p : Knot O × I) (e : (g p).2 = 7) : p.2 = 1 := by
    have a : ((g p).1,7) ∈ doubled m := by
      rw [←e,Prod.mk.eta,←gr];exact mem_range_self _
    let x : Knot O := ⟨_,(at_seven m _).mp a⟩
    have y := j ((last x).trans (Prod.ext rfl e.symm))
    have d := congrArg Prod.snd y
    exact d.symm
  have c (x : Knot O) : g (x,1) = collar O (x,0) :=
    (last x).trans (Prod.ext rfl (add_zero _).symm)
  obtain ⟨u,n,w,a,y⟩ := chain j collar_i low (fun p => le_add_of_nonneg_right p.2.2.1) cut c
  rw [gr] at w
  exact ⟨u,n,w,fun x => ((a x).trans (z x)).trans (l x),
    fun x => (y x).trans (Prod.ext rfl (show (7:ℝ)+1 = 8 by norm_num))⟩

def liftCap : W ≃ₜ W where
  toFun p := (p.1,p.2+8)
  invFun p := (p.1,p.2-8)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable (c : Round.Cap O)
def upperCore := {p : W | 0 ≤ p.2 ∧ p ∈ c.core}

lemma union : Round.removed m.c m.a c = added m ∪ liftCap '' upperCore c := by
  ext ⟨x,t⟩
  have j : (x,t) ∈ liftCap '' upperCore c ↔ 8 ≤ t ∧ (x,t-8) ∈ c.core := by
    have k := liftCap.injective.mem_set_image (s:=upperCore c) (a:=liftCap.symm (x,t))
    rw [liftCap.apply_symm_apply] at k
    exact k.trans (and_congr_left' sub_nonneg)
  rw [mem_union,j,added,mem_union,double_eq,collar_range]
  change (0 ≤ t ∧ (if t ≤ 7 then Round.event m.c m.a x (min t (7-t))
    else if t ≤ 8 then x ∉ O else (x,t-8) ∈ c.core)) ↔ _
  rcases lt_trichotomy t 7 with k|k|k
  · rw [if_pos k.le]
    have n : ¬8 ≤ t := by linarith
    simp [k.le,not_le.mpr k,n]
  · subst t;norm_num [ground]
  rw [if_neg (not_le.mpr k)]
  rcases lt_trichotomy t 8 with v|v|v
  · simp [v.le,k.le,not_le.mpr v,not_le.mpr k,show 0 ≤ t by linarith]
  · subst t
    have e : (x,(0:ℝ)) ∈ c.core ↔ x ∉ O := by rw [←c.trace];simp
    norm_num [e]
  simp [v.le,not_le.mpr v,not_le.mpr k,show 0 ≤ t by linarith]

end BK.Geo.Skin
