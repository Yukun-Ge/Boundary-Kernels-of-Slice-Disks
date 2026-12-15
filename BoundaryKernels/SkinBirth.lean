import BoundaryKernels.SkinOld
import BoundaryKernels.SkinPair

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
def born : C(Disc,W) := ⟨fun p => (panel p.val,1/2),by unfold panel point;fun_prop⟩
def rise : C(Rim × I,W) :=
  ⟨fun p => (panel p.1.val,1/2+2*p.2.val),by unfold panel point;fun_prop⟩
def dish := range born ∪ range rise
lemma born_i : Injective born := by
  intro p q e
  exact Subtype.ext (panel_i (congrArg (fun z : W => z.1) e))
lemma rise_i : Injective rise := by
  intro p q e
  have r : 1/2+2*p.2.val = 1/2+2*q.2.val := congrArg (fun z : W => z.2) e
  exact Prod.ext (Subtype.ext (panel_i (congrArg (fun z : W => z.1) e))) (Subtype.ext (by linarith))
lemma rise_top (x : Rim) : rise (x,1) = (panel x.val,saddle) :=
  Prod.ext rfl (show (1:ℝ)/2+2*1 = 5/2 by norm_num)
lemma bowl : ∃ u : C(Disc,W), Injective u ∧ range u = dish ∧
    (∀ x, u (bd x) = (panel x.val,saddle)) ∧ (∀ p, (u p).2 = saddle ↔ ‖p.val‖ = 1) := by
  have e : ∀ p q, born p = rise q ↔ p = bd q.1 ∧ q.2 = 0 := by
    intro p q
    constructor
    · intro k
      have h : (1:ℝ)/2 = 1/2+2*q.2.val := congrArg (fun z : W => z.2) k
      exact ⟨Subtype.ext (panel_i (congrArg (fun z : W => z.1) k)),
        Subtype.ext (show (q.2:ℝ) = 0 by linarith)⟩
    rintro ⟨rfl,k⟩
    exact Prod.ext rfl (show (1:ℝ)/2 = 1/2+2*q.2.val by rw [k];norm_num)
  obtain ⟨u,i,r,b⟩ := diskJoin born_i rise_i e
  have v (x : Rim) := (b x).trans (rise_top x)
  refine ⟨u,i,r,v,fun p => ?_⟩
  constructor
  · intro k
    have w : u p ∈ range born ∪ range rise := r ▸ (mem_range_self (f:=u) p)
    rcases w with ⟨x,h⟩|⟨⟨x,t⟩,h⟩
    · rw [←h] at k
      norm_num [born,saddle] at k
    have f : 1/2+2*(t:ℝ) = 5/2 := (congrArg Prod.snd h).trans k
    have g : t = 1 := Subtype.ext (show (t:ℝ) = 1 by linarith)
    subst t
    rw [i (h.symm.trans (b x).symm)]
    exact unit x
  intro j
  obtain ⟨x,rfl⟩ := is_bd p j
  rw [v]
variable {O : Set E} (h : Old O) {a : Cuff.Box (space O)}
include h in
lemma free_dish (p : W) (m : p ∈ dish) : p.1 ∈ O := by
  rcases m with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact panel_free h _ (small x)
  exact panel_free h _ (unit x.1).le
namespace Feet
variable (b : Feet a)
include h in
include b in
theorem disk :
    ∃ g : C(Strip,W), Injective g ∧ range g = dish ∧
      (∀ z, g (z,0) = ribbon a (z,1)) ∧
      (∀ p, (g p).2 = saddle ↔ p.2 = 0 ∨ |p.1.val| = 1 ∨ p.2 = 1) ∧
      (∀ p, last a (g p) ↔ |p.1.val| = 1 ∨ p.2 = 1) := by
  obtain ⟨d,i,r,l,s⟩ := bowl
  obtain ⟨f,j,k,n⟩ := markDisk b.pos b.le
  let g := d.comp f
  have gi : Injective g := i.comp j.1
  have gr : range g = dish := by
    change range (d ∘ f) = _
    rw [range_comp,j.2.range_eq,image_univ,r]
  have bot (z : J) : g (z,0) = ribbon a (z,1) := by
    change d (f (z,0)) = (wing a z 1,saddle)
    rw [k,l,b.marked]
  have eq (p : Strip) := (s (f p)).trans (n p)
  refine ⟨g,gi,gr,bot,eq,fun p => ?_⟩
  constructor
  · rintro ⟨m,y⟩
    rcases (eq p).mp m with e|e
    · have z : g p = ribbon a (p.1,1) := by rw [←bot,←e]
      exact .inl ((ribbon_last (a:=a) (p.1,1)).mp (z ▸ (show last a (g p) from ⟨m,y⟩)))
    exact e
  intro q
  have v : (g p).2 = saddle := (eq p).mpr (.inr q)
  refine ⟨v,fun m => ?_⟩
  have old : (g p).1 ∈ O := free_dish h _ (gr ▸ (mem_range_self (f:=g) p))
  have c : (g p).1 ∉ space O := by
    obtain ⟨x,w⟩ := is_bd (f p) ((s _).mp v)
    change (d (f p)).1 ∉ _
    rw [←w,l];exact rim_off x
  obtain ⟨z,y,t|t⟩ := from_chart _ c m
  · rw [t,tip₀] at old
    exact b.onOld z old
  have u : p = (z,0) := gi (by rw [bot];exact Prod.ext t v)
  subst p
  rcases q with q|q
  · exact y.ne q
  exact zero_ne_one q
end Feet

end BK.Geo.Skin
