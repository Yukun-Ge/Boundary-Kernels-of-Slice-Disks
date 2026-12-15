import BoundaryKernels.Torus

/-! The wall of a product splits into two open pieces. Their overlap is
the open vertical side. Paths to the bottom, top and mid-height are explicit. -/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid.Wall
open Cylinder
variable {X : Type} [TopologicalSpace X] (S : Set X)

def low : Set (wall S) := {p | p.val.2 < (1 : I)}
def high : Set (wall S) := {p | (0 : I) < p.val.2}
abbrev middle := ↥(low S ∩ high S)

theorem patches : OpenPair (low S) (high S) := by
  refine ⟨isOpen_lt (continuous_subtype_val.snd) continuous_const,
    isOpen_lt continuous_const (continuous_subtype_val.snd),fun x => ?_⟩
  rcases lt_or_ge x.val.2 (1 : I) with h|h
  · exact Or.inl h
  · exact Or.inr ((show (0 : I) < 1 from zero_lt_one).trans_le h)

def down : C(X,low S) :=
  ⟨fun t => ⟨bottom S t,(show (0 : I) < 1 from zero_lt_one)⟩,(bottom S).continuous.subtype_mk _⟩

def up : C(X,high S) :=
  ⟨fun t => ⟨⟨(t,1), Or.inr (Or.inr rfl)⟩,(show (0 : I) < 1 from zero_lt_one)⟩,
    ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _⟩

def mid : C(S,middle S) :=
  ⟨fun t => ⟨⟨(t.val,Weight.half),Or.inr (Or.inl t.property)⟩,
    show Weight.half < (1 : I) from Subtype.coe_lt_coe.mp (by norm_num [Weight.half]),
    show (0 : I) < Weight.half from Subtype.coe_lt_coe.mp (by norm_num [Weight.half])⟩,
    by fun_prop⟩

omit [TopologicalSpace X] in
theorem side (t : middle S) : t.val.val.1 ∈ S := by
  rcases t.val.property with h|h|h
  · exact ((ne_of_gt t.property.2) h).elim
  · exact h
  · exact ((ne_of_lt t.property.1) h).elim

def midProject : C(middle S,S) :=
  ⟨fun t => ⟨t.val.val.1,side S t⟩,by fun_prop⟩

def project : C(wall S,X) := (proj X).comp (incl S)
def πlow : C(low S,X) := (project S).comp (inc (low S))
def πhigh : C(high S,X) := (project S).comp (inc (high S))

theorem descend (t : low S) : Joined (down S (πlow S t)) t := by
  let h := t.val.val.2
  have o : (0 : I) ≤ h := h.2.1
  have w (s : I) : (t.val.val.1,line 0 h s) ∈ wall S := by
    rcases t.val.property with e|e|e
    · left
      change line 0 h s = 0
      rw [show h = 0 from e,at_same]
    · exact Or.inr (Or.inl e)
    · exact ((ne_of_lt t.property) e).elim
  refine ⟨⟨⟨fun s => ⟨⟨(t.val.val.1,line 0 h s),w s⟩,
    lt_of_le_of_lt (between o s).2 t.property⟩,by fun_prop⟩,?_,?_⟩⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (at0 0 h)))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (at1 0 h)))

theorem ascend (t : high S) : Joined (up S (πhigh S t)) t := by
  let h := t.val.val.2
  have o : h ≤ (1 : I) := h.2.2
  have w (s : I) : (t.val.val.1,line h 1 s) ∈ wall S := by
    rcases t.val.property with e|e|e
    · exact ((ne_of_gt t.property) e).elim
    · exact Or.inr (Or.inl e)
    · right; right
      change line h 1 s = 1
      rw [show h = 1 from e,at_same]
  apply Joined.symm
  refine ⟨⟨⟨fun s => ⟨⟨(t.val.val.1,line h 1 s),w s⟩,
    lt_of_lt_of_le t.property (between o s).1⟩,by fun_prop⟩,?_,?_⟩⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (at0 h 1)))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (at1 h 1)))

theorem level (t : middle S) : Joined (mid S (midProject S t)) t := by
  let h := t.val.val.2
  let u := Weight.half
  have h₀ : (0 : I) < h := t.property.2
  have h₁ : h < (1 : I) := t.property.1
  have u₀ : (0 : I) < u := (mid S (midProject S t)).property.2
  have u₁ : u < (1 : I) := (mid S (midProject S t)).property.1
  have aux (a b : I) (hab : a ≤ b) (ha : (0 : I) < a) (hb : b < (1 : I)) :
      Joined (⟨⟨(t.val.val.1,a),Or.inr (Or.inl (side S t))⟩,hab.trans_lt hb,ha⟩ : middle S)
        (⟨⟨(t.val.val.1,b),Or.inr (Or.inl (side S t))⟩,hb,ha.trans_le hab⟩ : middle S) := by
    refine ⟨⟨⟨fun s => ⟨⟨(t.val.val.1,line a b s),Or.inr (Or.inl (side S t))⟩,
      (between hab s).2.trans_lt hb,ha.trans_le (between hab s).1⟩,by fun_prop⟩,?_,?_⟩⟩
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (at0 a b)))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (at1 a b)))
  rcases le_total u h with e|e
  · exact aux _ _ e u₀ h₁
  · exact (aux _ _ e h₀ u₁).symm

theorem connected_by {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    [PathConnectedSpace A] (s : C(A,Y)) (r : C(Y,A)) (h : ∀ t, Joined (s (r t)) t) :
    PathConnectedSpace Y :=
  ⟨Nonempty.map s (inferInstance : Nonempty A),fun x y => (h x).symm.trans
    (Joined.trans ⟨(PathConnectedSpace.somePath _ _).map s.continuous⟩ (h y))⟩

theorem low_connected [PathConnectedSpace X] : PathConnectedSpace (low S) :=
  connected_by (down S) (πlow S) (descend S)
theorem high_connected [PathConnectedSpace X] : PathConnectedSpace (high S) :=
  connected_by (up S) (πhigh S) (ascend S)
theorem middle_connected [PathConnectedSpace S] : PathConnectedSpace (middle S) :=
  connected_by (mid S) (midProject S) (level S)

theorem wall_connected [PathConnectedSpace X] [PathConnectedSpace S] :
    PathConnectedSpace (wall S) := by
  letI := low_connected S
  letI := high_connected S
  exact connected_join (patches S) (mid S (Classical.choice (inferInstance : Nonempty S)))

end BK.Geo.Grid.Wall

