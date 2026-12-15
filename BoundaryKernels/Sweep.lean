import BoundaryKernels.Bridge

/-! Actual deformations of the two open patches and their intersection. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

open Strip

lemma mix_low {p q : I} (hp : p ≠ 0) (hq : q ≠ 0) (s : I) : blend s p q ≠ 0 := by
  have h (t : I) (ht : t ≠ 0) : 0 < (t:ℝ) :=
    lt_of_le_of_ne t.2.1 (fun e => ht (Subtype.ext e.symm))
  have hm := lt_min (h p hp) (h q hq)
  intro e
  have v : (1 - (s:ℝ)) * p + s * q = 0 := congrArg Subtype.val e
  linarith [mul_le_mul_of_nonneg_left (min_le_left (p:ℝ) (q:ℝ)) (sub_nonneg.mpr s.2.2),
    mul_le_mul_of_nonneg_left (min_le_right (p:ℝ) (q:ℝ)) s.2.1]

lemma mix_high {p q : I} (hp : p ≠ 1) (hq : q ≠ 1) (s : I) : blend s p q ≠ 1 := by
  have h (t : I) (ht : t ≠ 1) : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e => ht (Subtype.ext e))
  have hm := max_lt (h p hp) (h q hq)
  intro e
  have v : (1 - (s:ℝ)) * p + s * q = 1 := congrArg Subtype.val e
  linarith [mul_le_mul_of_nonneg_left (le_max_left (p:ℝ) (q:ℝ)) (sub_nonneg.mpr s.2.2),
    mul_le_mul_of_nonneg_left (le_max_right (p:ℝ) (q:ℝ)) s.2.1]

def ray (d : I) : C(K × I,C(I,J a b)) :=
  ContinuousMap.curry (⟨fun t => edge a b (t.1.1,blend t.2 d t.1.2),by
    apply (edge a b).continuous.comp
    apply continuous_fst.fst.prodMk
    unfold blend
    fun_prop⟩ : C((K × I) × I,J a b))

def stay {S : Type} [TopologicalSpace S] (f : C(S,J a b)) : C(S,C(I,J a b)) :=
  ContinuousMap.curry (f.comp ⟨Prod.fst,continuous_fst⟩)

def move (d : I) := localFn a b (stay a b (L a b)) (stay a b (R a b)) (ray a b d)

lemma moveL (d : I) (s : I) (x : X) : move a b d (L a b x) s = L a b x := by
  unfold move localFn stay L
  dsimp only
  rfl
lemma moveR (d : I) (s : I) (y : Y) : move a b d (R a b y) s = R a b y := by
  unfold move localFn stay R
  dsimp only
  rfl

variable {T : Set (J a b)}
structure ToLevel (T : Set (J a b)) (d : I) : Prop where
  op : IsOpen T
  left : ∀ k, edge a b (k,0) ∈ T → d = 0
  right : ∀ k, edge a b (k,1) ∈ T → d = 1
  keep : ∀ k t s, edge a b (k,t) ∈ T → edge a b (k,blend s d t) ∈ T

namespace ToLevel
variable {a b} {d : I} (h : ToLevel a b T d)
include h

lemma el (k : K) (hx : edge a b (k,0) ∈ T) :
    ray a b d (k,0) = stay a b (L a b) (a k) := by
  ext s
  change edge a b (k,blend s d 0) = L a b (a k)
  rw [h.left k hx,blend_same,low]

lemma er (k : K) (hx : edge a b (k,1) ∈ T) :
    ray a b d (k,1) = stay a b (R a b) (b k) := by
  ext s
  change edge a b (k,blend s d 1) = R a b (b k)
  rw [h.right k hx,blend_same,high]

lemma acts {k : K} {t : I} (e : edge a b (k,t) ∈ T) (s : I) :
    move a b d (edge a b (k,t)) s = edge a b (k,blend s d t) := by
  unfold move
  rw [edge_value _ _ _ _ _ h.el h.er e];rfl

lemma inside (x : J a b) (s : I) : x ∈ T → move a b d x s ∈ T := by
  induction x using casesJ a b with
  | h x => rw [moveL];exact id
  | i y => rw [moveR];exact id
  | k k t =>
    intro hx
    rw [h.acts hx]
    exact h.keep _ _ _ hx

def sweep : C(I × T,T) :=
  let m : C(T,C(I,J a b)) := ⟨_,on_open a b h.op _ _ _ h.el h.er⟩
  ⟨fun u => ⟨move a b d u.2.val u.1,h.inside _ _ u.2.property⟩,
    (m.uncurry.continuous.comp continuous_swap).subtype_mk _⟩

lemma finish (x : T) : h.sweep (1,x) = x := by
  apply Subtype.ext
  change move a b d x.val 1 = x.val
  obtain ⟨x,hx⟩ := x
  change move a b d x 1 = x
  induction x using casesJ a b with
  | h x => rw [moveL]
  | i y => rw [moveR]
  | k k t => rw [h.acts hx,blend1]

end ToLevel

def half : I := ⟨1/2,by constructor <;> norm_num⟩
lemma half_low : half ≠ 0 := by intro h; have e : (1:ℝ)/2 = 0 := congrArg Subtype.val h;norm_num at e
lemma half_high : half ≠ 1 := by intro h; have e : (1:ℝ)/2 = 1 := congrArg Subtype.val h;norm_num at e

lemma first : ToLevel a b (U a b) 0 :=
  ⟨(cover a b).first,fun _ _ => rfl,fun _ h => (h rfl).elim,fun _ _ s h => mix_high zero_ne_one h s⟩
lemma second : ToLevel a b (V a b) 1 :=
  ⟨(cover a b).second,fun _ h => (h rfl).elim,fun _ _ => rfl,fun _ _ s h => mix_low one_ne_zero h s⟩
lemma common : ToLevel a b (W a b) half :=
  ⟨(first a b).op.inter (second a b).op,fun _ h => (h.2 rfl).elim,fun _ h => (h.1 rfl).elim,
    fun _ _ s h => ⟨mix_high half_high h.1 s,mix_low half_low h.2 s⟩⟩

end BK.Geo.Bridge
