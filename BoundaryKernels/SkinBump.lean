import BoundaryKernels.SkinAttach

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

namespace Foot
variable {K : Type} [TopologicalSpace K] (d : Foot K)

lemma both : Covered d.base d.peak := by
  rintro ⟨x,t⟩
  obtain ⟨a,b⟩ := d.bound x
  have p : 0 < 1+d.r x := by linarith
  rcases le_total (2*(t:ℝ)) (1+d.r x) with v|v
  · let u : I := ⟨2*(t:ℝ)/(1+d.r x),div_nonneg (by linarith [t.2.1]) p.le,
      (div_le_one p).mpr v⟩
    exact .inl ⟨(x,u),Prod.ext rfl (Subtype.ext (show 2*(t:ℝ)/(1+d.r x)*(1+d.r x)/2 = t by
      rw [div_mul_cancel₀ _ p.ne'];ring))⟩
  by_cases k : x ∈ range d.e
  swap
  · rw [d.rest _ k] at v
    exact .inl ⟨(x,1),Prod.ext rfl (Subtype.ext (show (1:ℝ)*(1+d.r x)/2 = t by
      rw [d.rest _ k];linarith [t.2.2]))⟩
  obtain ⟨z,rfl⟩ := k
  rw [d.value] at v
  let y := 2*(t:ℝ)-1-|z.val|
  obtain ⟨g,h,j,l⟩ := up (x:=z.val) (t:=y) (by unfold y;linarith) (by unfold y;linarith [t.2.2])
  let q : Strip := (⟨_,j⟩,⟨_,l⟩)
  have r : foot q = z := Subtype.ext g
  have s : yof q.1.val q.2 = y := h
  right
  refine ⟨q,Prod.ext (show d.e (foot q) = d.e z by rw [r]) (Subtype.ext ?_)⟩
  change top q = t
  have w := high q
  rw [s,r] at w
  unfold y at w
  linarith

lemma lowFoot (z : J) : foot (z,0) = z := by
  apply Subtype.ext
  change xof z.val 0 = _
  unfold xof clamp
  rw [neg_zero,min_eq_left (le_max_left ..)];ring

lemma meet (p : K × I) (q : Strip) :
    d.base p = d.peak q ↔ p.1 = d.e q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
  obtain ⟨x,t⟩ := p
  obtain ⟨z,u⟩ := q
  change _ ↔ x = d.e z ∧ t = 1 ∧ u = 0
  constructor
  · intro k
    have e : x = d.e (foot (z,u)) := congrArg Prod.fst k
    have b : (t:ℝ)*(1+d.r x)/2 = top (z,u) := congrArg (fun p => (p.2:ℝ)) k
    rw [e,d.value] at b
    have v := high (z,u)
    dsimp only at v
    have non := abs_nonneg (foot (z,u)).val
    have r := (down (x:=z.val) u.2.1).2.2.2
    have w := mul_le_of_le_one_left (by linarith : 0 ≤ 1+|(foot (z,u)).val|) t.2.2
    have a : u = 0 := Subtype.ext (r.2.mp (by linarith [r.1]))
    subst u
    rw [lowFoot] at e
    exact ⟨e,Subtype.ext (show (t:ℝ) = 1 by nlinarith [r.1,t.2.2]),rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  refine Prod.ext (show d.e z = d.e (foot (z,0)) by rw [lowFoot]) (Subtype.ext ?_)
  change (1:ℝ)*(1+d.r (d.e z))/2 = (1+max |z.val| 0)/2
  rw [d.value,max_eq_left (abs_nonneg _),one_mul]

lemma base_top (x : K) (t : I) : (d.base (x,t)).2 = 1 ↔ t = 1 ∧ d.r x = 1 := by
  rw [Subtype.ext_iff]
  change (t:ℝ)*(1+d.r x)/2 = 1 ↔ _
  obtain ⟨a,b⟩ := d.bound x
  have l := mul_le_of_le_one_left (by linarith : 0 ≤ 1+d.r x) t.2.2
  constructor
  · intro h
    have j : d.r x = 1 := by linarith
    rw [j] at h
    exact ⟨Subtype.ext (show (t:ℝ) = 1 by linarith),j⟩
  rintro ⟨rfl,h⟩;rw [h];norm_num
lemma peak_top (p : Strip) : (d.peak p).2 = 1 ↔ |p.1.val| = 1 ∨ p.2 = 1 := by
  rw [Subtype.ext_iff]
  change top p = 1 ↔ _
  unfold top
  have l := p.2.2.2
  rcases le_total |p.1.val| (p.2:ℝ) with e|e
  · rw [max_eq_right e]
    constructor
    · exact fun h => .inr (Subtype.ext (show (p.2:ℝ) = 1 by linarith))
    rintro (h|h)
    · linarith
    rw [h];norm_num
  rw [max_eq_left e]
  constructor
  · exact fun h => .inl (by linarith)
  rintro (h|h)
  · linarith
  rw [h] at e
  norm_num at e
  linarith [jb p.1]

theorem attach {B : Type} [TopologicalSpace B] [T2Space K] [CompactSpace K]
    {f : C(K × I,B)} {g : C(Strip,B)} (i : Injective f) (j : Injective g)
    (e : ∀ p q, f p = g q ↔ p.1 = d.e q.1 ∧ p.2 = 1 ∧ q.2 = 0)
    (L : B → Prop)
    (u : ∀ x t, L (f (x,t)) ↔ t = 1 ∧ d.r x = 1)
    (v : ∀ p, L (g p) ↔ |p.1.val| = 1 ∨ p.2 = 1) :
    ∃ a : C(K × I,B), Injective a ∧ range a = range f ∪ range g ∧
      (∀ x, a (x,0) = f (x,0)) ∧ (∀ p, L (a p) ↔ p.2 = 1) := by
  obtain ⟨a,b,l,r⟩ := glue d.base_inj d.peak_inj d.both i j
    (fun p q => (d.meet p q).trans (e p q).symm)
  refine ⟨a,b,ranges d.both l r,fun x => ?_,fun p => ?_⟩
  · have h : d.base (x,0) = (x,0) :=
      Prod.ext rfl (Subtype.ext (show (0:ℝ)*(1+d.r x)/2 = 0 by ring))
    exact (congrArg a h.symm).trans (l (x,0))
  rcases d.both p with ⟨⟨x,t⟩,rfl⟩|⟨q,rfl⟩
  · rw [l,u,base_top]
  rw [r,v,peak_top]
end Foot

end BK.Geo.Skin
