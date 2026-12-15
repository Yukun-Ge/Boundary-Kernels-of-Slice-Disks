import BoundaryKernels.Secant

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

/- A compact presentation is enough to transfer an embedding. -/
abbrev J := ↥(Icc (-1:ℝ) 1)
abbrev W := E × ℝ
abbrev Strip := J × I
abbrev Disc := ↥(Metric.closedBall (0 : D) 1)
abbrev Rim := ↥(Metric.sphere (0 : D) 1)
variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B]

theorem descend [CompactSpace X] [T2Space A] (p : C(X,A)) (q : C(X,B))
    (s : Surjective p) (f : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ u : C(A,B), Injective u ∧ ∀ x, u (p x) = q x := by
  let h := p.continuous.isClosedMap.isQuotientMap p.continuous s
  let b : FactorsThrough q p := fun x y e => (f x y).mp e
  let u := h.lift q b
  have e : ∀ x, u (p x) = q x := fun x => DFunLike.congr_fun (h.lift_comp q b) x
  refine ⟨u,?_,e⟩
  intro x y g
  obtain ⟨r,rfl⟩ := s x
  obtain ⟨t,rfl⟩ := s y
  rw [e,e] at g
  exact (f r t).mpr g

def Covered (l : X → A) (r : Y → A) := ∀ z, (∃ x, l x = z) ∨ (∃ y, r y = z)
def paste (l : C(X,A)) (r : C(Y,A)) : C(X ⊕ Y,A) :=
  ⟨Sum.elim l r, continuous_sum_dom.mpr ⟨l.continuous,r.continuous⟩⟩

theorem glue [CompactSpace X] [CompactSpace Y] [T2Space A]
    {l : C(X,A)} {r : C(Y,A)} {f : C(X,B)} {g : C(Y,B)}
    (a : Injective l) (b : Injective r) (h : Covered l r)
    (i : Injective f) (j : Injective g)
    (e : ∀ x y, l x = r y ↔ f x = g y) :
    ∃ u : C(A,B), Injective u ∧ (∀ x, u (l x) = f x) ∧ (∀ y, u (r y) = g y) := by
  have s : Surjective (paste l r) := by
    intro z
    rcases h z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨Sum.inl x,rfl⟩
    · exact ⟨Sum.inr y,rfl⟩
  have k : ∀ x y, paste l r x = paste l r y ↔ paste f g x = paste f g y := by
    rintro (x|x) (y|y)
    · exact a.eq_iff.trans i.eq_iff.symm
    · exact e x y
    · exact eq_comm.trans ((e y x).trans eq_comm)
    · exact b.eq_iff.trans j.eq_iff.symm
  obtain ⟨u,v,w⟩ := descend _ _ s k
  exact ⟨u,v,fun x => w (.inl x),fun y => w (.inr y)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B] in
theorem ranges {l : X → A} {r : Y → A} {f : X → B} {g : Y → B} {u : A → B}
    (h : Covered l r) (a : ∀ x, u (l x) = f x) (b : ∀ y, u (r y) = g y) :
    range u = range f ∪ range g := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rcases h x with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ⟨x,(a x).symm⟩
    exact .inr ⟨x,(b x).symm⟩
  rintro (⟨x,rfl⟩|⟨x,rfl⟩)
  · exact ⟨_,a x⟩
  exact ⟨_,b x⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem onto_range {f : X → Y} {p : Set Y}
    (eq : range f = p) (x : Y) : (∃ t, f t = x) ↔ x ∈ p := Set.ext_iff.mp eq x

theorem emb [CompactSpace X] [T2Space A] {f : C(X,A)} (i : Injective f) :
    IsEmbedding f := by
  let e : X ≃ ↥(range f) := Equiv.ofInjective f i
  have c : Continuous e := f.continuous.subtype_mk _
  exact IsEmbedding.subtypeVal.comp c.homeoOfEquivCompactToT2.isEmbedding

theorem homeo [CompactSpace X] [T2Space A] (f : C(X,A)) (i : Injective f)
    {s : Set A} (r : range f = s) : ∃ e : X ≃ₜ ↥s, ∀ x, (e x).val = f x := by
  subst s
  exact ⟨(emb i).toHomeomorph,fun _ => rfl⟩

end BK.Geo.Skin
