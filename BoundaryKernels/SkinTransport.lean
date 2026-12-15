import BoundaryKernels.SkinWindow
import BoundaryKernels.SkinCylinder

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (h : Old O) (m : Round.Design O)
def first : Door :=
  ⟨Round.lift m.c m.w,Round.rimMap m.c m.w,Round.lower_fixed _ _,Round.at_top _ _⟩
def second : Door :=
  ⟨Round.onBand m.w m.a,Round.bandEnd m.w m.a,Round.based _ _,Round.band_top _ _⟩

def adjust : W ≃ₜ W := ((second m).map 2).trans ((first m).map 0)
def forward : Set W := {p | 0 ≤ p.2 ∧ p.2 ≤ mid ∧ Round.event m.c m.a p.1 p.2}
lemma init (x : E) {t : ℝ} (k : t ≤ 0) : adjust m (x,t) = (x,t) := by
  change (first m).act 0 ((second m).act 2 (x,t)) = _
  rw [Door.before _ _ _ (by linarith : t ≤ 2),Door.before _ _ _ k]
lemma one (p : P) :
    adjust m (p.1,p.2.val) = ((Round.lift m.c m.w p).1,(Round.lift m.c m.w p).2.val) := by
  change (first m).act 0 ((second m).act 2 (p.1,p.2.val)) = _
  rw [Door.before _ _ _ (show p.2.val ≤ 2 by linarith [p.2.2.2])]
  simpa only [Door.shift,zero_add] using ((first m).within 0 p)
lemma two (x : E) {t : ℝ} (k : 1 ≤ t) (l : t ≤ 2) :
    adjust m (x,t) = (Round.rimMap m.c m.w x,t) := by
  change (first m).act 0 ((second m).act 2 (x,t)) = _
  rw [Door.before _ _ _ l,Door.after _ _ _ (by linarith : 0+1 ≤ t)];rfl
lemma three (p : P) :
    adjust m (p.1,2+p.2.val) = Door.shift 2 (Round.changeBand m.c m.w m.a p) := by
  change (first m).act 0 ((second m).act 2 (Door.shift 2 p)) = _
  rw [Door.within]
  let v := (second m).m p
  exact (first m).after 0 v.1 (show 0+1 ≤ 2+v.2.val by linarith [v.2.2.1])
lemma four (x : E) {t : ℝ} (k : 3 ≤ t) :
    adjust m (x,t) = (Round.exitMap m.c m.w m.a x,t) := by
  change (first m).act 0 ((second m).act 2 (x,t)) = _
  rw [Door.after _ _ _ (show 2+1 ≤ t by linarith),Door.after _ _ _ (show 0+1 ≤ t by linarith)]
  rfl
lemma terminal (p : W) : (adjust m p).2 = mid ↔ p.2 = mid := by
  obtain ⟨x,t⟩ := p
  change _ ↔ t = mid
  have k : 3 ≤ mid := by norm_num [mid]
  constructor
  · intro e
    let q := (Round.exitMap m.c m.w m.a).symm (adjust m (x,t)).1
    have a : (x,t) = (q,mid) := by
      apply (adjust m).injective
      rw [four m q k]
      exact Prod.ext (by simp [q]) e
    exact (Prod.mk.inj a).2
  rintro rfl;rw [four m x k]

include h
lemma on_strip (x : E) {t : ℝ} (k : 0 ≤ t) (v : t ≤ mid) :
    (x,t) ∈ forward m ↔ (x,t) ∉ Round.screen m.c m.w h m.a := by
  change (0 ≤ t ∧ t ≤ mid ∧ Round.event m.c m.a x t) ↔ _
  rw [and_iff_right k,and_iff_right v,Round.forward_eq _ _ _ h m.quiet _ k
    (by unfold mid at v;linarith),not_not]

lemma first_iff (p : P) : adjust m (p.1,p.2.val) ∈ forward m ↔ (p.1,p.2.val) ∈ flat m.a := by
  let q := Round.lift m.c m.w p
  rw [one]
  change (q.1,q.2.val) ∈ forward m ↔ _
  rw [on_strip h m _ q.2.2.1 (by unfold mid;linarith [q.2.2.2]),
    Round.slice₁,at_birth _ h p.1 p.2]
  exact not_congr (Round.carried _ _ p)
lemma third_iff (p : P) : adjust m (p.1,2+p.2.val) ∈ forward m ↔ (p.1,2+p.2.val) ∈ flat m.a := by
  let q := Round.changeBand m.c m.w m.a p
  rw [three]
  change (q.1,2+q.2.val) ∈ forward m ↔ _
  rw [on_strip h m _ (by linarith [q.2.2.1] : 0 ≤ 2+q.2.val) (by unfold mid;linarith [q.2.2.2]),
    Round.slice₃,at_surgery _ p.1 p.2]
  exact not_congr (Round.carried _ _ p)

theorem transport (p : W) : adjust m p ∈ forward m ↔ p ∈ flat m.a := by
  obtain ⟨x,t⟩ := p
  by_cases k : 0 ≤ t
  swap
  · rw [init m x (not_le.mp k).le]
    exact iff_of_false (fun u => k u.1) (fun v => k (limits _ v).1)
  by_cases v : t ≤ mid
  swap
  · rw [four m x (by unfold mid at v;linarith)]
    exact iff_of_false (fun u => v u.2.1) (fun u => v (limits _ u).2)
  rcases le_total t 1 with a|a
  · exact first_iff h m (x,⟨t,k,a⟩)
  rcases le_total t 2 with b|b
  · rw [two m x a b,on_strip h _ _ k v,Round.slice₂ _ _ _ _ _ ⟨a,b⟩,
      between _ x (by linarith) (by unfold saddle;linarith)]
    have z := (Round.slice₂ m.c m.w h m.a (Round.rimMap m.c m.w x) (s:=1) (by norm_num)).symm
    exact not_congr (z.trans ((Round.slice₁ m.c m.w h m.a _ 1).trans (Round.seam m.c m.w h x)))
  rcases le_total t 3 with c|c
  · let u : I := ⟨t-2,by constructor <;> linarith⟩
    have e : t = 2+u.val := by unfold u;dsimp;ring
    rw [e]
    exact third_iff h m (x,u)
  rw [four m x c,on_strip h _ _ k v,Round.slice₄ _ _ _ _ _ ⟨c,by unfold mid at v;linarith⟩,
    beyond _ x (by unfold saddle;linarith) v]
  have z := (Round.slice₄ m.c m.w h m.a (Round.exitMap m.c m.w m.a x) (s:=2+((1:I):ℝ)) (by norm_num)).symm
  exact not_congr (z.trans ((Round.slice₃ m.c m.w h m.a _ 1).trans (Round.finish m.c m.w m.a x)))

section
variable [CompactSpace (Knot O)]
theorem annulus (b : Feet m.a) :
    ∃ f : C(Knot O × I,W), Injective f ∧ range f = forward m ∧
      (∀ x, f (x,0) = (x.val,0)) ∧ (∀ p, (f p).2 = mid ↔ p.2 = 1) := by
  obtain ⟨f,i,r,l,t⟩ := cylindrical b h
  refine ⟨(adjust m : C(W,W)).comp f,(adjust m).injective.comp i,?_,fun x => ?_,fun p => ?_⟩
  · change range (adjust m ∘ f) = forward m
    ext p
    obtain ⟨q,rfl⟩ := (adjust m).surjective p
    rw [range_comp,r,(adjust m).injective.mem_set_image,transport h]
  · change adjust m (f (x,0)) = _
    rw [l,init _ _ le_rfl]
  exact (terminal m _).trans (t _)
end

end BK.Geo.Skin
