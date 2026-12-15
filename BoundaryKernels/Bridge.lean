import BoundaryKernels.GeneralCover
import BoundaryKernels.Strip

/-! Double mapping cylinders with both structure maps arbitrary. All topologies
are the quotient or induced topologies. No embedding assumption on the legs. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

abbrev Raw (X Y K : Type) := X ⊕ Y ⊕ (K × I)
inductive End : Raw X Y K → Raw X Y K → Prop
  | low (k : K) : End (.inr (.inr (k,0))) (.inl (a k))
  | high (k : K) : End (.inr (.inr (k,1))) (.inr (.inl (b k)))

abbrev J := Quot (End a b)

def L : C(X,J a b) := ⟨fun x => Quot.mk _ (.inl x),continuous_quot_mk.comp continuous_inl⟩
def R : C(Y,J a b) := ⟨fun y => Quot.mk _ (.inr (.inl y)),
  continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩
def edge : C(K × I,J a b) := ⟨fun v => Quot.mk _ (.inr (.inr v)),
  continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

lemma low (k : K) : edge a b (k,0) = L a b (a k) := Quot.sound (End.low k)
lemma high (k : K) : edge a b (k,1) = R a b (b k) := Quot.sound (End.high k)

theorem casesJ {P : J a b → Prop} (h : ∀ x, P (L a b x)) (i : ∀ y, P (R a b y))
    (k : ∀ s t, P (edge a b (s,t))) (z : J a b) : P z := by
  induction z using Quot.inductionOn with
  | h z =>
    rcases z with x|y|⟨s,t⟩
    · exact h x
    · exact i y
    · exact k s t

def glue (p : C(X,Z)) (q : C(Y,Z)) (r : C(K × I,Z))
    (e : ∀ k, r (k,0) = p (a k)) (f : ∀ k, r (k,1) = q (b k)) : C(J a b,Z) :=
  let F : Raw X Y K → Z := Sum.elim p (Sum.elim q r)
  have h : ∀ x y, End a b x y → F x = F y := by
    intro x y u
    cases u with
    | low k => exact e k
    | high k => exact f k
  ⟨Quot.lift F h,continuous_quot_lift h (continuous_sum_dom.mpr ⟨p.continuous,
    continuous_sum_dom.mpr ⟨q.continuous,r.continuous⟩⟩)⟩

def ht : C(J a b,I) := glue a b (.const _ 0) (.const _ 1) ⟨Prod.snd,continuous_snd⟩
  (fun _ => rfl) (fun _ => rfl)

def U : Set (J a b) := {z | ht a b z ≠ 1}
def V : Set (J a b) := {z | ht a b z ≠ 0}
abbrev W := U a b ∩ V a b

theorem cover : OpenPair (U a b) (V a b) where
  first := isOpen_ne_fun (ht a b).continuous continuous_const
  second := isOpen_ne_fun (ht a b).continuous continuous_const
  union z := by
    by_cases h : ht a b z = 1
    · exact Or.inr (show ht a b z ≠ 0 by rw [h];exact one_ne_zero)
    · exact Or.inl h

/-- Assemble a chart on any open height range. Endpoint compatibility
is needed only at the ends present in that chart. -/
def localFn (p : C(X,Z)) (q : C(Y,Z)) (r : C(K × I,Z)) : J a b → Z :=
  let h := fun v : K × I => if v.2 = 0 then p (a v.1) else if v.2 = 1 then q (b v.1) else r v
  let F : Raw X Y K → Z := Sum.elim p (Sum.elim q h)
  have hF : ∀ x y, End a b x y → F x = F y := by
    intro x y u
    cases u with
    | low k => exact if_pos rfl
    | high k =>
      change (if (1:I) = 0 then _ else if (1:I) = 1 then _ else _) = _
      rw [if_neg one_ne_zero,if_pos rfl];rfl
  Quot.lift F hF

variable {T : Set (J a b)}
lemma edge_value (p : C(X,Z)) (q : C(Y,Z)) (r : C(K × I,Z))
    (e : ∀ k, edge a b (k,0) ∈ T → r (k,0) = p (a k))
    (f : ∀ k, edge a b (k,1) ∈ T → r (k,1) = q (b k))
    {k : K} {t : I} (h : edge a b (k,t) ∈ T) :
    localFn a b p q r (edge a b (k,t)) = r (k,t) := by
  by_cases h0 : t = 0
  · subst t; rw [low,e k h];rfl
  by_cases h1 : t = 1
  · subst t; rw [high,f k h];rfl
  change (if t = 0 then _ else if t = 1 then _ else _) = _
  rw [if_neg h0,if_neg h1]

theorem on_open (h : IsOpen T) (p : C(X,Z)) (q : C(Y,Z)) (r : C(K × I,Z))
    (e : ∀ k, edge a b (k,0) ∈ T → r (k,0) = p (a k))
    (f : ∀ k, edge a b (k,1) ∈ T → r (k,1) = q (b k)) :
    Continuous (fun t : T => localFn a b p q r t.val) := by
  apply continuousOn_iff_continuous_restrict.mp
  rw [isQuotientMap_quot_mk.continuousOn_isOpen_iff h]
  have c : Continuous (Sum.elim p (Sum.elim q r)) :=
    continuous_sum_dom.mpr ⟨p.continuous,continuous_sum_dom.mpr ⟨q.continuous,r.continuous⟩⟩
  apply c.continuousOn.congr
  rintro (x|y|⟨s,t⟩) ht'
  · rfl
  · rfl
  · exact edge_value a b p q r e f ht'
end BK.Geo.Bridge
