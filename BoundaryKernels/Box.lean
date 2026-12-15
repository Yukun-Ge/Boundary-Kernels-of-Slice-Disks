import BoundaryKernels.Mirror
import BoundaryKernels.Fusion

/-! A split planar rectangular component. Coordinates in the plane are x,z.
The open half-space x>1/2 is disjoint from the old link. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

def In (v : E) : Prop := 1 < v.1.1 ∧ v.1.1 < 3 ∧ -1 < v.2 ∧ v.2 < 1
def Out (v : E) : Prop := v.1.1 < 1 ∨ 3 < v.1.1 ∨ v.2 < -1 ∨ 1 < v.2
def Side (v : E) : Prop := 1/2 < v.1.1
def Clear (v : E) : Prop := v.1.2 ≠ 0 ∨ Out v

def oldSlit (O : Set E) := {v | v ∈ O ∧ Clear v}
def space (O : Set E) := {v | v ∈ O ∧ (Clear v ∨ In v)}
def region := {v | Side v ∧ Clear v}
def side := {v | Side v}
def panel := {v | In v}

theorem panel_open : IsOpen panel :=
  (isOpen_lt continuous_const continuous_fst.fst).inter
    ((isOpen_lt continuous_fst.fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
theorem outside_open : IsOpen {v | Out v} :=
  (isOpen_lt continuous_fst.fst continuous_const).union
    ((isOpen_lt continuous_const continuous_fst.fst).union
      ((isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)))
theorem clear_open : IsOpen {v | Clear v} :=
  (isOpen_ne_fun continuous_fst.snd continuous_const).union outside_open
theorem side_open : IsOpen side := isOpen_lt continuous_const continuous_fst.fst

lemma outside {p : E} (h : In p) : ¬ Out p := by
  rcases h with ⟨a,b,c,d⟩
  rintro (e|e|e|e) <;> linarith
lemma in_side {p : E} (h : In p) : Side p := by unfold Side; linarith [h.1]

structure Old (O : Set E) : Prop where
  op : IsOpen O
  end₀ : ∀ᶠ x in 𝓝 (Fusion.line 0), x ∈ O ↔ x.1 ≠ (Fusion.line 0).1
  empty : ∀ x, Side x → x ∈ O

variable {O : Set E} (h : Old O)
include h in
theorem straight : Fusion.Straight (space O) := by
  refine ⟨h.op.inter (clear_open.union panel_open),?_,?_⟩
  · have e : ∀ᶠ x in 𝓝 (Fusion.line 0), Clear x :=
      clear_open.mem_nhds (Or.inr (Or.inl (show (0:ℝ) < 1 from zero_lt_one)))
    filter_upwards [e,h.end₀] with x h1 h2
    exact ⟨fun t => h2.mp t.1,fun t => ⟨h2.mpr t,Or.inl h1⟩⟩
  · let S := {p : E | Side p ∧ p.1.1 < 3 ∧ -1 < p.2 ∧ p.2 < 1}
    have op : IsOpen S := side_open.inter ((isOpen_lt continuous_fst.fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
    have hs : Fusion.line 1 ∈ S := by norm_num [S,Side,Fusion.line]
    filter_upwards [op.mem_nhds hs] with x hx
    obtain ⟨s,a,b,c⟩ := hx
    change x ∈ O ∧ ((x.1.2 ≠ 0 ∨ Out x) ∨ In x) ↔ x.1 ≠ ((1:ℝ),(0:ℝ))
    constructor
    · rintro ⟨_,(hz|hz)|hz⟩ he
      · exact hz (congrArg Prod.snd he)
      · have e : x.1.1 = 1 := congrArg Prod.fst he
        rcases hz with t|t|t|t <;> linarith
      · have e : x.1.1 = 1 := congrArg Prod.fst he
        linarith [hz.1]
    · intro ne
      refine ⟨h.empty _ s,?_⟩
      by_cases eq : x.1.2 = 0
      · rcases lt_or_gt_of_ne (show x.1.1 ≠ 1 from fun e => ne (Prod.ext e eq)) with e|e
        · exact Or.inl (Or.inr (Or.inl e))
        · exact Or.inr ⟨e,a,b,c⟩
      exact Or.inl (Or.inl eq)

def lerp (t : I) (x y : ℝ) := (1-(t:ℝ)) * x + t * y
lemma lc : Continuous (fun z : I × ℝ × ℝ => lerp z.1 z.2.1 z.2.2) := by
  unfold lerp; fun_prop
@[simp] lemma lerp0 (x y : ℝ) : lerp 0 x y = x := by simp [lerp]
@[simp] lemma lerp1 (x y : ℝ) : lerp 1 x y = y := by simp [lerp]
lemma pos {a b c : ℝ} (h : a < b) (g : a < c) (t : I) : a < lerp t b c := by
  unfold lerp
  linarith [lt_min h g,mul_le_mul_of_nonneg_left (min_le_left b c) (sub_nonneg.mpr t.2.2),
    mul_le_mul_of_nonneg_left (min_le_right b c) t.2.1]
lemma neg {a b c : ℝ} (h : b < a) (g : c < a) (t : I) : lerp t b c < a := by
  unfold lerp
  linarith [max_lt h g,mul_le_mul_of_nonneg_left (le_max_left b c) (sub_nonneg.mpr t.2.2),
    mul_le_mul_of_nonneg_left (le_max_right b c) t.2.1]

def segment (p q : E) (t : I) : E :=
  ((lerp t p.1.1 q.1.1,lerp t p.1.2 q.1.2),lerp t p.2 q.2)
@[simp] lemma segment0 (p q : E) : segment p q 0 = p := by simp [segment]
@[simp] lemma segment1 (p q : E) : segment p q 1 = q := by simp [segment]
theorem panelLine {p q : E} (a : In p) (b : In q) (t : I) : In (segment p q t) :=
  ⟨pos a.1 b.1 t,neg a.2.1 b.2.1 t,pos a.2.2.1 b.2.2.1 t,neg a.2.2.2 b.2.2.2 t⟩

theorem shrink {S : Set E} (p : S) (h : ∀ q : S, ∀ t, segment p q t ∈ S) :
    ContractibleSpace S := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have H : ContinuousMap.Homotopy (ContinuousMap.const _ p) (ContinuousMap.id S) :=
    { toFun := fun u => ⟨segment p u.2 u.1,h u.2 u.1⟩
      continuous_toFun := by unfold segment lerp; fun_prop
      map_zero_left := fun q => Subtype.ext (segment0 _ _)
      map_one_left := fun q => Subtype.ext (segment1 _ _) }
  exact ⟨_,⟨H.symm⟩⟩

instance : ContractibleSpace side :=
  shrink ⟨((2,0),0),by norm_num [side,Side]⟩ fun q t => pos (by norm_num : (1:ℝ)/2 < 2) q.property t
instance : ContractibleSpace panel :=
  shrink ⟨((2,0),0),by norm_num [panel,In]⟩ fun q t =>
    panelLine (p:=((2,0),0)) (by norm_num [In]) q.property t
end BK.Geo.Split
