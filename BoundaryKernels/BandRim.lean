import BoundaryKernels.FirstEvent
import BoundaryKernels.NormalPlane

/-! A spatial patch for band surgery and its overlap.
The overlap is an open slab minus a flat strip. A loop runs from
the lower to the upper side round one end and back round the other.
Its class generates the full fundamental group of the overlap. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cuff
open Grid Arc Split


def Wide (x : ℝ) := x < -1 ∨ 1 < x
def Thin (x : ℝ) := -1 < x ∧ x < 1
def slab : Set E := {v | Thin v.2}
def miss (v : E) := v.1.2 ≠ 0 ∨ Wide v.1.1
def rim : Set E := {v | Thin v.2 ∧ miss v}
theorem inside : Thin 0 := by norm_num [Thin]
theorem thinLine {a b : ℝ} (p : Thin a) (q : Thin b) (t : I) : Thin (lerp t a b) :=
  ⟨pos p.1 q.1 t,neg p.2 q.2 t⟩

instance : ContractibleSpace slab := shrink ⟨((0,0),0),inside⟩ fun q t => thinLine inside q.property t

abbrev P := Normal.Outside 0
abbrev b := (Normal.diamond 0).start.val
abbrev w := (Normal.diamond 0).generator

def inflate (x y : ℝ) := 2*x / (|x|+|y|)
lemma minus {x : ℝ} (h : x < 0) : inflate x 0 = -2 := by
  rw [inflate,abs_zero,add_zero,abs_of_neg h]
  rw [div_eq_iff (neg_ne_zero.mpr h.ne)]
  ring
lemma plus {x : ℝ} (h : 0 < x) : inflate x 0 = 2 := by
  rw [inflate,abs_zero,add_zero,abs_of_pos h]
  field_simp
lemma apart (p : P) : |p.val.1.1| + |p.val.1.2| ≠ 0 := by
  rcases p.property with h|h <;> positivity

def insert : C(P,rim) where
  toFun p := ⟨((inflate p.val.1.1 p.val.1.2,p.val.1.2),0),inside,by
    by_cases h : p.val.1.2 = 0
    · right
      have a := p.property.resolve_right (not_ne_iff.mpr h)
      change Wide (inflate _ _)
      rcases lt_or_gt_of_ne a with r|r
      · rw [h,minus r];norm_num [Wide]
      · rw [h,plus r];norm_num [Wide]
    · exact Or.inl h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk (Continuous.prodMk ?_ (by fun_prop)) continuous_const
    exact Continuous.div (by fun_prop) (by fun_prop) apart

def project : C(↥rim,P) where
  toFun p := ⟨(p.val.1,0),by
    rcases p.property.2 with h|h|h
    · exact Or.inr h
    · exact Or.inl (show p.val.1.1 ≠ 0 by linarith)
    · exact Or.inl (show p.val.1.1 ≠ 0 by linarith)⟩
  continuous_toFun := by fun_prop

lemma stay (p : rim) (t : I) : segment (insert (project p)).val p.val t ∈ rim := by
  refine ⟨thinLine inside p.property.1 t,?_⟩
  change lerp t p.val.1.2 p.val.1.2 ≠ 0 ∨
    Wide (lerp t (inflate p.val.1.1 p.val.1.2) p.val.1.1)
  rw [show lerp t p.val.1.2 p.val.1.2 = p.val.1.2 by unfold lerp; ring]
  by_cases e : p.val.1.2 = 0
  · right
    rw [e]
    rcases p.property.2.resolve_left (not_ne_iff.mpr e) with h|h
    · rw [minus (show p.val.1.1 < 0 by linarith)]
      exact Or.inl (neg (by norm_num) h t)
    · rw [plus (show 0 < p.val.1.1 by linarith)]
      exact Or.inr (pos (by norm_num) h t)
  exact Or.inl e

def slide : C(I × rim,rim) := by
  refine ⟨fun p => ⟨_,stay p.2 p.1⟩, Continuous.subtype_mk ?_ _⟩
  have c : Continuous (fun p : E × E × I => Split.segment p.1 p.2.1 p.2.2) := by
    unfold Split.segment lerp; fun_prop
  exact c.comp (((continuous_subtype_val.comp insert.continuous).comp
    (project.continuous.comp continuous_snd)).prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
lemma s0 (p : rim) : slide (0,p) = insert (project p) := Subtype.ext (segment0 _ _)
lemma s1 (p : rim) : slide (1,p) = p := Subtype.ext (segment1 _ _)
def path (p : rim) : Path (insert (project p)) p :=
  ⟨⟨fun t => slide (t,p),by fun_prop⟩,s0 p,s1 p⟩

instance pc : PathConnectedSpace rim := by
  letI := (Normal.belt 0).connected
  refine ⟨⟨insert b⟩,fun x y => ?_⟩
  exact ⟨(path x).symm.trans (((PathConnectedSpace.somePath (project x) (project y)).map
    insert.continuous).trans (path y))⟩

theorem onto : Function.Surjective (induced insert b) := by
  letI := (Normal.belt 0).connected
  let z := insert b
  apply move_surj _ (based b (project z))
  intro a
  let v := (along (route (path z))).symm a
  have H := Bridge.natural (insert.comp project) (ContinuousMap.id _) slide s0 s1 z
    (path z) (fun _ => rfl) v
  rw [induced_id,induced_comp] at H
  exact ⟨_,H.symm.trans ((along (route (path z))).apply_symm_apply a)⟩

abbrev start := insert b
abbrev around := induced insert b w
theorem cycles (a : Pi1 start) : ∃ n : ℤ, a = around ^ n := by
  obtain ⟨q,rfl⟩ := onto a
  obtain ⟨n,rfl⟩ := (Normal.belt 0).generated q
  exact ⟨n,map_zpow _ _ _⟩

end BK.Geo.Cuff
