import BoundaryKernels.SkinGlue

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {K B : Type} [TopologicalSpace K] [TopologicalSpace B]

def early : C(K × I,K × I) where
  toFun p := (p.1,⟨(p.2:ℝ)/2,by constructor <;> linarith [p.2.2.1,p.2.2.2]⟩)
  continuous_toFun := by fun_prop
def late : C(K × I,K × I) where
  toFun p := (p.1,⟨(1+(p.2:ℝ))/2,by constructor <;> linarith [p.2.2.1,p.2.2.2]⟩)
  continuous_toFun := by fun_prop

lemma both : Covered (early (K:=K)) late := by
  rintro ⟨x,t⟩
  rcases le_total (2*(t:ℝ)) 1 with e|e
  · exact .inl ⟨(x,⟨2*(t:ℝ),by constructor <;> linarith [t.2.1]⟩),
      Prod.ext rfl (Subtype.ext (show 2*(t:ℝ)/2 = t by ring))⟩
  exact .inr ⟨(x,⟨2*(t:ℝ)-1,by constructor <;> linarith [t.2.2]⟩),
    Prod.ext rfl (Subtype.ext (show (1+(2*(t:ℝ)-1))/2 = t by ring))⟩

theorem pair [T2Space K] [CompactSpace K] {f g : C(K × I,B)}
    (i : Injective f) (j : Injective g)
    (e : ∀ p q, f p = g q ↔ p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0) :
    ∃ u : C(K × I,B), Injective u ∧ (∀ p, u (early p) = f p) ∧
      (∀ p, u (late p) = g p) ∧ (∀ x, u (x,0) = f (x,0)) ∧
      (∀ x, u (x,1) = g (x,1)) ∧ range u = range f ∪ range g := by
  have a : Injective (early (K:=K)) := by
    intro p q k
    have h : (p.2:ℝ)/2 = (q.2:ℝ)/2 := congrArg (fun z => (z.2:ℝ)) k
    exact Prod.ext ((Prod.mk.inj (show (_,_) = (_,_) from k)).1) (Subtype.ext (by linarith))
  have b : Injective (late (K:=K)) := by
    intro p q k
    have h : (1+(p.2:ℝ))/2 = (1+(q.2:ℝ))/2 := congrArg (fun z => (z.2:ℝ)) k
    exact Prod.ext ((Prod.mk.inj (show (_,_) = (_,_) from k)).1) (Subtype.ext (by linarith))
  have c : ∀ p q, early p = late q ↔ f p = g q := by
    intro p q
    rw [e]
    constructor
    · intro k
      have h : (p.2:ℝ)/2 = (1+(q.2:ℝ))/2 := congrArg (fun z => (z.2:ℝ)) k
      exact ⟨(Prod.mk.inj (show (_,_) = (_,_) from k)).1,Subtype.ext (by change (p.2:ℝ) = 1;linarith [p.2.2.2,q.2.2.1]),
        Subtype.ext (by change (q.2:ℝ) = 0;linarith [p.2.2.2,q.2.2.1])⟩
    rintro ⟨d,h,k⟩
    exact Prod.ext d (Subtype.ext (show (p.2:ℝ)/2 = (1+(q.2:ℝ))/2 by rw [h,k];norm_num))
  obtain ⟨u,v,l,r⟩ := glue a b both i j c
  refine ⟨u,v,l,r,fun x => ?_,fun x => ?_,ranges both l r⟩
  · have h : early (x,0) = (x,0) := Prod.ext rfl (Subtype.ext (show (0:ℝ)/2 = 0 by norm_num))
    exact (congrArg u h.symm).trans (l (x,0))
  have h : late (x,1) = (x,1) := Prod.ext rfl (Subtype.ext (show (1+(1:ℝ))/2 = 1 by norm_num))
  exact (congrArg u h.symm).trans (r (x,1))

end BK.Geo.Skin
