import BoundaryKernels.SkinFlat

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (h : Old O) {a : Cuff.Box (space O)}
lemma joint_outer (x : E) (e : x ∉ a.B) : (x,saddle) ∈ joined a :=
  (at_joint _ _).mpr (fun k => e (.inl k))

theorem cylindrical [CompactSpace (Knot O)] (b : Feet a) (o : Old O) :
    ∃ f : C(Knot O × I,W), Injective f ∧ range f = flat a ∧
      (∀ x, f (x,0) = (x.val,0)) ∧ (∀ p, (f p).2 = mid ↔ p.2 = 1) := by
  obtain ⟨f,i,r,z,l⟩ := b.initial o
  let g : C(Knot O × I,W) :=
    ⟨fun p => ((f (p.1,1)).1,saddle+p.2.val),by fun_prop⟩
  have t (x : Knot O) : last a (f (x,1)) := (l _).mpr rfl
  have gi : Injective g := by
    intro p q k
    have u := congrArg Prod.fst k
    change (f (p.1,1)).1 = (f (q.1,1)).1 at u
    have d : saddle+p.2.val = saddle+q.2.val := congrArg (fun x : W => x.2) k
    have v := i (Prod.ext u ((t p.1).1.trans (t q.1).1.symm))
    exact Prod.ext (Prod.mk.inj v).1 (Subtype.ext (by linarith))
  have low (p : Knot O × I) : (f p).2 ≤ saddle :=
    (lower a (x:=(f p).1) (t:=(f p).2) (r ▸ (mem_range_self (f:=f) p))).2
  have e : ∀ p q, f p = g q ↔ p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
    intro p q
    constructor
    · intro k
      have u := congrArg Prod.fst k
      change (f p).1 = (f (q.1,1)).1 at u
      have d : (f p).2 = saddle+q.2.val := congrArg (fun x : W => x.2) k
      have j : (f p).2 = saddle := by linarith [low p,q.2.2.1]
      have v := i (Prod.ext u (j.trans (t q.1).1.symm))
      have a1 := congrArg Prod.fst v
      have a2 := congrArg Prod.snd v
      exact ⟨a1,a2,Subtype.ext (show q.2.val = 0 by linarith)⟩
    rintro ⟨v,m,n⟩
    change f p = ((f (q.1,1)).1,saddle+q.2.val)
    rw [←v,n,←m]
    exact Prod.ext rfl (((l p).mpr m).1.trans (add_zero saddle).symm)
  obtain ⟨u,j,y,w,k,_,q⟩ := pair i gi e
  refine ⟨u,j,?_,fun x => (k x).trans (z x),?_⟩
  · rw [q,r,flat]
    apply congrArg (joined a ∪ ·)
    ext ⟨x,s⟩
    constructor
    · rintro ⟨⟨v,d⟩,e⟩
      have a1 : (f (v,1)).1 = x := congrArg (fun p : W => p.1) e
      have a2 : saddle+d.val = s := congrArg (fun p : W => p.2) e
      subst x;subst s
      exact ⟨le_add_of_nonneg_right d.2.1,show saddle+d.val ≤ mid by unfold saddle mid;linarith [d.2.2],(t v).2⟩
    rintro ⟨v,d,c⟩
    change saddle ≤ s at v
    change s ≤ mid at d
    have u := joint_outer (a:=a) x c
    rw [←r] at u
    obtain ⟨⟨y,z⟩,e⟩ := u
    have eq : z = 1 := (l _).mp (by rw [e];exact ⟨rfl,c⟩)
    subst z
    refine ⟨(y,⟨s-saddle,sub_nonneg.mpr v,by unfold saddle;unfold mid at d;linarith⟩),?_⟩
    change ((f (y,1)).1,saddle+(s-saddle)) = _
    rw [e,add_sub_cancel]
  intro p
  rcases Skin.both p with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [y]
    have v := low x
    change (f x).2 = mid ↔ (Skin.early x).2 = 1
    rw [Subtype.ext_iff]
    change (f x).2 = 7/2 ↔ x.2.val/2 = 1
    unfold saddle at v
    constructor <;> intro <;> exfalso <;> linarith [x.2.2.2]
  rw [w,Subtype.ext_iff]
  change (5:ℝ)/2+x.2.val = 7/2 ↔ (1+x.2.val)/2 = 1
  constructor <;> intro <;> linarith

end BK.Geo.Skin
