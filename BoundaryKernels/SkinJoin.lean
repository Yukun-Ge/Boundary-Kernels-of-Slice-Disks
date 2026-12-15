import BoundaryKernels.SkinBirth

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (h : Old O) {a : Cuff.Box (space O)}
def joined (a : Cuff.Box (space O)) :=
  range (startPiece O) ∪ (range (ribbon a) ∪ dish)

namespace Feet
variable (b : Feet a)
include b h
lemma pad : ∃ g : C(Strip,W), Injective g ∧ range g = range (ribbon a) ∪ dish ∧
    (∀ z, g (z,0) = ribbon a (z,0)) ∧
    (∀ p, last a (g p) ↔ |p.1.val| = 1 ∨ p.2 = 1) := by
  obtain ⟨d,i,r,l,_,v⟩ := b.disk h
  have meet : ∀ p q, ribbon a p = d q ↔ p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
    intro p q
    constructor
    · intro k
      have c : wing a p.1 p.2 ∈ O := free_dish h _ (show ribbon a p ∈ dish by
        rw [k,←r];exact mem_range_self _)
      have z : wing a p.1 p.2 ∉ space O := by
        have e : d q ∈ dish := by rw [←r];exact mem_range_self _
        change (ribbon a p).1 ∉ _
        have u : (ribbon a p).2 = saddle := rfl
        rw [k] at u ⊢
        rcases e with ⟨t,e⟩|⟨t,e⟩
        · rw [←e] at u;norm_num [born,saddle] at u
        rw [←e];exact rim_off t.1
      have u : p.2 = 1 := (ends_only a _ _ z).resolve_left fun f => b.onOld p.1
        (by rw [←tip₀,←f];exact c)
      have e : (p.1,0) = q := i ((l _).trans (by rw [←u];exact k))
      have v1 := congrArg Prod.fst e
      have v2 := congrArg Prod.snd e
      exact ⟨v1,u,v2.symm⟩
    rintro ⟨e,t,s⟩
    exact (congrArg (ribbon a) (show p = (q.1,1) from Prod.ext e t)).trans
      ((l _).symm.trans (congrArg d (Prod.ext rfl s.symm)))
  obtain ⟨g,j,L,R,k,_,y⟩ := pair ribbon_i i meet
  rw [r] at y
  refine ⟨g,j,y,k,fun p => ?_⟩
  rcases Skin.both p with ⟨q,rfl⟩|⟨q,rfl⟩
  · rw [L,ribbon_last]
    have m : (Skin.early q).2 ≠ 1 := fun a =>
      have t : (q.2:ℝ)/2 = 1 := congrArg Subtype.val a
      by linarith [q.2.2.2]
    exact (or_iff_left m).symm
  rw [R,v]
  have m : (Skin.late q).2 = 1 ↔ q.2 = 1 := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change (1+(q.2:ℝ))/2 = 1 ↔ (q.2:ℝ) = 1
    constructor <;> intro <;> linarith
  rw [m];rfl

theorem initial [CompactSpace (Knot O)] :
    ∃ f : C(Knot O × I,W), Injective f ∧ range f = joined a ∧
      (∀ x, f (x,0) = (x.val,0)) ∧ (∀ p, last a (f p) ↔ p.2 = 1) := by
  obtain ⟨d,r,u⟩ := b.foot h
  obtain ⟨g,i,w,k,v⟩ := b.pad h
  have m : ∀ p q, startPiece O p = g q ↔ p.1 = d.e q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
    intro p q
    rw [r]
    constructor
    · intro e
      have j : startPiece O p ∈ range (ribbon a) ∪ dish := by
        rw [←w,e];exact mem_range_self _
      rcases j with ⟨⟨z,t⟩,l⟩|j
      swap
      · exact (p.1.property (free_dish h _ j)).elim
      have a1 : wing a z t = p.1.val := congrArg (fun z : W => z.1) l
      have a2 : (5:ℝ)/2 = 5/2*(p.2:ℝ) := congrArg (fun z : W => z.2) l
      have y := b.left_hit h z t (a1.symm ▸ p.1.property)
      subst t
      have zq : (z,0) = q := i ((k z).trans (l.trans e))
      rw [tip₀] at a1
      rw [←zq]
      exact ⟨Subtype.ext a1.symm,Subtype.ext (show (p.2:ℝ) = 1 by linarith),rfl⟩
    rintro ⟨a1,a2,a3⟩
    have e : q = (q.1,0) := Prod.ext rfl a3
    rw [e,k]
    change (p.1.val,saddle*(p.2:ℝ)) = (wing a q.1 0,saddle)
    rw [tip₀,a1,a2];simp [arc]
  have m1 : ∀ x t, last a (startPiece O (x,t)) ↔ t = 1 ∧ d.r x = 1 := by
    intro x t
    change saddle*(t:ℝ) = saddle ∧ x.val ∉ a.B ↔ _
    rw [u,show saddle*(t:ℝ) = saddle ↔ t = 1 by
      rw [Subtype.ext_iff];change (5:ℝ)/2*(t:ℝ) = 5/2 ↔ (t:ℝ) = 1
      constructor <;> intro <;> linarith]
  obtain ⟨f,j,y,l,z⟩ := d.attach start_i i m (last a) m1 v
  rw [w] at y
  exact ⟨f,j,y,fun x => (l x).trans (Prod.ext rfl (mul_zero saddle)),z⟩
end Feet

end BK.Geo.Skin
