import BoundaryKernels.Mirror

/-! The complement of an elementary movie in X × I with a single
critical level at one half. The central complement is Z, the full
complements at lower and upper levels are A and B. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cut
open Grid Strip

structure Step (X : Type) [TopologicalSpace X] where
  A : Set X
  B : Set X
  Z : Set X
  za : Z ⊆ A
  zb : Z ⊆ B
  op : IsOpen Z

variable {X : Type} [TopologicalSpace X] (s : Step X)
def low (t : I) := (t:ℝ) < 1/2
def high (t : I) := 1/2 < (t:ℝ)
lemma lo : low 0 := by norm_num [low]
lemma hi : high 1 := by norm_num [high]

def body : Set (X × I) :=
  {q | q.1 ∈ s.Z ∨ (low q.2 ∧ q.1 ∈ s.A) ∨ (high q.2 ∧ q.1 ∈ s.B)}
def below : Set (body s) := {q | q.val.1 ∈ s.Z ∨ low q.val.2}
def above : Set (body s) := {q | q.val.1 ∈ s.Z ∨ high q.val.2}
abbrev both := below s ∩ above s

theorem atlas : OpenPair (below s) (above s) := by
  have u : IsOpen {q : body s | q.val.1 ∈ s.Z} :=
    s.op.preimage continuous_subtype_val.fst
  refine ⟨u.union (isOpen_lt (continuous_subtype_val.snd.subtype_val) continuous_const),
    u.union (isOpen_lt continuous_const (continuous_subtype_val.snd.subtype_val)),?_⟩
  rintro ⟨x,(a|a|a)⟩
  · exact Or.inl (Or.inl a)
  · exact Or.inl (Or.inr a.1)
  · exact Or.inr (Or.inr a.1)

theorem atBoth (q : body s) : q ∈ both s ↔ q.val.1 ∈ s.Z := by
  constructor
  · rintro ⟨a|a,b|b⟩
    · exact a
    · exact a
    · exact b
    · exact False.elim ((not_lt.mpr (le_of_lt a)) b)
  · exact fun h => ⟨Or.inl h,Or.inl h⟩

structure Slide (T : Set (body s)) (D : Set X) (d : I) : Prop where
  pr : ∀ x : T, x.val.val.1 ∈ D
  enter : ∀ x : D, ∃ e : (x.val,d) ∈ body s, (⟨(x.val,d),e⟩ : body s) ∈ T
  move : ∀ (x : T) (t : I), ∃ e : (x.val.val.1,blend t d x.val.val.2) ∈ body s,
    (⟨(x.val.val.1,blend t d x.val.val.2),e⟩ : body s) ∈ T

variable {s} {T : Set (body s)} {D : Set X} {d : I}
def Slide.collar (h : Slide s T D d) : Collar D T where
  core := ⟨fun x => ⟨⟨(x.val,d),(h.enter x).choose⟩,(h.enter x).choose_spec⟩,
    by fun_prop⟩
  ret := ⟨fun x => ⟨x.val.val.1,h.pr x⟩,by fun_prop⟩
  retract _ := rfl
  hom := ⟨fun q => ⟨⟨(q.2.val.val.1,blend q.1 d q.2.val.val.2),
    (h.move q.2 q.1).choose⟩,(h.move q.2 q.1).choose_spec⟩,by unfold blend;fun_prop⟩
  start x := Subtype.ext (Subtype.ext (Prod.ext rfl (blend0 d x.val.val.2)))
  finish x := Subtype.ext (Subtype.ext (Prod.ext rfl (blend1 d x.val.val.2)))
  fixed t _ := Subtype.ext (Subtype.ext (Prod.ext rfl (blend_same t d)))

variable (s)
theorem lower : Slide s (below s) s.A 0 := by
  have f (x : below s) : x.val.val.1 ∈ s.A := by
    rcases x.val.property with a|a|a
    · exact s.za a
    · exact a.2
    · exact x.property.elim (fun e => s.za e) (fun e => False.elim (not_lt.mpr (le_of_lt e) a.1))
  refine ⟨f,fun x => ⟨Or.inr (Or.inl ⟨lo,x.property⟩),Or.inr lo⟩,?_⟩
  intro x t
  rcases x.property with a|a
  · exact ⟨Or.inl a,Or.inl a⟩
  have u : low (blend t 0 x.val.val.2) := by
    change (1-(t:ℝ))*0+(t:ℝ)*(x.val.val.2:ℝ) < 1/2
    linarith [show (x.val.val.2:ℝ) < 1/2 from a,
      mul_le_mul_of_nonneg_right t.2.2 x.val.val.2.2.1]
  exact ⟨Or.inr (Or.inl ⟨u,f x⟩),Or.inr u⟩

theorem upper : Slide s (above s) s.B 1 := by
  have f (x : above s) : x.val.val.1 ∈ s.B := by
    rcases x.val.property with a|a|a
    · exact s.zb a
    · exact x.property.elim (fun e => s.zb e) (fun e => False.elim (not_lt.mpr (le_of_lt e) a.1))
    · exact a.2
  refine ⟨f,fun x => ⟨Or.inr (Or.inr ⟨hi,x.property⟩),Or.inr hi⟩,?_⟩
  intro x t
  rcases x.property with a|a
  · exact ⟨Or.inl a,Or.inl a⟩
  have u : high (blend t 1 x.val.val.2) := by
    change 1/2 < (1-(t:ℝ))*1+(t:ℝ)*(x.val.val.2:ℝ)
    linarith [show 1/2 < (x.val.val.2:ℝ) from a,
      mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr x.val.val.2.2.2)]
  exact ⟨Or.inr (Or.inr ⟨u,f x⟩),Or.inr u⟩

theorem central : Slide s (both s) s.Z Bridge.half := by
  have f (x : both s) := (atBoth s x.val).mp x.property
  exact ⟨f,fun x => ⟨Or.inl x.property,(atBoth s _).mpr x.property⟩,
    fun x _ => ⟨Or.inl (f x),(atBoth s _).mpr (f x)⟩⟩

end BK.Geo.Cut
