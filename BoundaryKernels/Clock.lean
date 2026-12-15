import BoundaryKernels.AtTime

/-! A change of time in the ambient product. It fixes both boundary
levels pointwise and sends time one half to any continuous height
with values in the open interval. The inverse uses 1 minus the height. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Timing
open Grid
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

@[ext] structure Clock (X : Type) [TopologicalSpace X] where
  val : C(X,ℝ)
  good : ∀ x, val x ∈ Ioo (0:ℝ) 1

variable {X : Type} [TopologicalSpace X] (c : Clock X)
def denom (a : ℝ) (t : I) := a*t + (1-a)*(1-(t:ℝ))
lemma den {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) (t : I) : 0 < denom a t := by
  have b := sub_pos.mpr h.2
  rcases t.2.1.eq_or_lt with v|v
  · simpa [denom,←v] using b
  exact add_pos_of_pos_of_nonneg (mul_pos h.1 v) (mul_nonneg b.le (sub_nonneg.mpr t.2.2))

def tick {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) (t : I) : I :=
  ⟨a*t / denom a t,div_nonneg (mul_nonneg h.1.le t.2.1) (den h t).le,
    (div_le_one (den h t)).mpr (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h.2.le) (sub_nonneg.mpr t.2.2)))⟩

lemma dual {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) : 1-a ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

variable {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1)
@[simp] lemma tick0 : tick h 0 = 0 := by apply Subtype.ext;simp [tick]
@[simp] lemma tick1 : tick h 1 = 1 := by apply Subtype.ext;simp [tick,denom,h.1.ne']
lemma undo (t : I) : tick (dual h) (tick h t) = t := by
  apply Subtype.ext
  change (1-a)*(tick h t:ℝ) / denom (1-a) (tick h t) = t
  rw [div_eq_iff (den (dual h) _).ne']
  change (1-a)*(a*t / denom a t) = t * ((1-a)*(a*t / denom a t) +
    (1-(1-a))*(1-a*t / denom a t))
  field_simp [(den h t).ne']
  unfold denom
  ring

lemma before (t : I) : (tick h t : ℝ) < a ↔ Cut.low t := by
  change a*t / denom a t < a ↔ (t:ℝ) < 1/2
  rw [div_lt_iff₀ (den h t),mul_lt_mul_iff_of_pos_left h.1]
  have f := sub_pos.mpr h.2
  unfold denom
  constructor
  · intro w;by_contra v;have v := le_of_not_gt v
    linarith [mul_le_mul_of_nonneg_left v f.le]
  · intro v;linarith [mul_lt_mul_of_pos_left v f]

lemma after (t : I) : a < (tick h t : ℝ) ↔ Cut.high t := by
  change a < a*t / denom a t ↔ 1/2 < (t:ℝ)
  rw [lt_div_iff₀ (den h t),mul_lt_mul_iff_of_pos_left h.1]
  have f := sub_pos.mpr h.2
  unfold denom
  constructor
  · intro w;by_contra v;have v := le_of_not_gt v
    linarith [mul_le_mul_of_nonneg_left v f.le]
  · intro v;linarith [mul_lt_mul_of_pos_left v f]

def reverse : Clock X := ⟨⟨fun x => 1-c.val x,by fun_prop⟩,fun x => dual (c.good x)⟩
def move (x : X × I) := (x.1,tick (c.good x.1) x.2)
theorem cm : Continuous (move c) := by
  apply continuous_fst.prodMk
  apply Continuous.subtype_mk
  apply Continuous.div
  · fun_prop
  · unfold denom;fun_prop
  exact fun x => (den (c.good x.1) x.2).ne'

def shift : X × I ≃ₜ X × I where
  toFun := move c
  invFun := move (reverse c)
  left_inv x := Prod.ext rfl (undo (c.good x.1) x.2)
  right_inv x := by
    have e : reverse (reverse c) = c := by
      apply Clock.ext
      apply ContinuousMap.ext
      exact fun x => sub_sub_cancel 1 (c.val x)
    have f : move (reverse (reverse c)) (move (reverse c) x) = x :=
      Prod.ext rfl (undo ((reverse c).good x.1) x.2)
    rwa [e] at f
  continuous_toFun := cm c
  continuous_invFun := cm (reverse c)

variable (s : Cut.Step X)
def tilted : Set (X × I) :=
  {q | q.1 ∈ s.Z ∨ ((q.2:ℝ) < c.val q.1 ∧ q.1 ∈ s.A) ∨ (c.val q.1 < q.2 ∧ q.1 ∈ s.B)}

lemma compare (x : X × I) : shift c x ∈ tilted c s ↔ x ∈ Cut.body s := by
  change (x.1 ∈ s.Z ∨ ((tick (c.good x.1) x.2:ℝ) < c.val x.1 ∧ x.1 ∈ s.A) ∨
    (c.val x.1 < (tick (c.good x.1) x.2:ℝ) ∧ x.1 ∈ s.B)) ↔ _
  rw [before,after];rfl
def equiv : ↥(Cut.body s) ≃ₜ tilted c s := (shift c).subtype (fun x => (compare c s x).symm)
theorem bottom (p : s.A) : (equiv c s (Cut.beginAt s p)).val = (p.val,0) :=
  Prod.ext rfl (tick0 (c.good p.val))
theorem top (p : s.B) : (equiv c s (Cut.endAt s p)).val = (p.val,1) :=
  Prod.ext rfl (tick1 (c.good p.val))

end BK.Geo.Timing
