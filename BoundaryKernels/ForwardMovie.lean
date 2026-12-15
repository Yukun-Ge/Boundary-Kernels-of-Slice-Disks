import BoundaryKernels.Stack
import BoundaryKernels.Movie
import BoundaryKernels.Quadratic

/-! Realize the first double mapping cylinder inside E × ℝ. Its
three closed pieces occupy [0,1], [1,2] and [2,3]. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
def stamp (s : ℝ) : P → W := fun p => (p.1,s+p.2)
lemma stamp_emb (s : ℝ) : IsEmbedding (stamp s) := by
  let b : ℝ ≃ₜ ℝ :=
    { toFun := fun t => s+t
      invFun := fun t => t-s
      left_inv := by intro t;simp
      right_inv := by intro t;simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have f : IsEmbedding (fun t : I => s+t) := b.isEmbedding.comp IsEmbedding.subtypeVal
  exact (Homeomorph.refl E).isEmbedding.prodMap f

def place (e : P ≃ₜ P) (S : Set P) (s : ℝ) : C(↥S,W) where
  toFun x := stamp s (e x.val)
  continuous_toFun := (stamp_emb _).continuous.comp (e.continuous.comp continuous_subtype_val)
lemma pe (e : P ≃ₜ P) (S : Set P) (s : ℝ) : IsEmbedding (place e S s) :=
  (stamp_emb s).comp (e.isEmbedding.comp IsEmbedding.subtypeVal)
lemma range_piece (e : P ≃ₜ P) (S : Set P) (s : ℝ) (p : P) :
    stamp s p ∈ range (place e S s) ↔ p ∈ carry e S := by
  constructor
  · rintro ⟨q,h⟩
    have b : e q.val = p := (stamp_emb s).injective h
    rw [←b,carried];exact q.property
  intro h
  exact ⟨⟨e.symm p,h⟩,congrArg (stamp s) (e.apply_symm_apply p)⟩

def mark (e : E ≃ₜ E) (S : Set E) : C(↥S,E) :=
  ⟨fun x => e x.val,e.continuous.comp continuous_subtype_val⟩
lemma me (e : E ≃ₜ E) (S : Set E) : IsEmbedding (mark e S) :=
  e.isEmbedding.comp IsEmbedding.subtypeVal

lemma face {S : Set P} {D : Set E} (f : C(↥D,↥S)) (e : P ≃ₜ P) (g : E ≃ₜ E)
    (t : I) (v : ∀ x, e (f x).val = (g x.val,t))
    (b : ∀ x, (g x,t) ∈ carry e S ↔ x ∈ D)
    (p : S) (k : (e p.val).2 = t) : p ∈ range f := by
  let x := g.symm (e p.val).1
  have r : (g x,t) = e p.val := Prod.ext (g.apply_symm_apply _) k.symm
  have n := (b x).mp (r.symm ▸ (carried e S p.val).mpr p.property)
  exact ⟨⟨x,n⟩,Subtype.ext (e.injective ((v _).trans r))⟩

variable (c : Size) (w : Width) {O : Set E} (h : Old O) (a : Box (space O))
abbrev firstPart := place (lift c w) (Split.ext h) 0
abbrev lastPart := place (changeBand c w a) a.exterior 2
abbrev bridgeMark := mark (rimMap c w) (space O)
abbrev finishMark := mark (exitMap c w a) a.B
lemma tip (x : space O) : lift c w (late h x).val = (rimMap c w x.val,1) := at_top _ _ _
lemma foot (x : space O) : changeBand c w a (a.initial x).val = (rimMap c w x.val,0) :=
  under _ _ _ _
lemma last (x : a.B) : changeBand c w a (a.final x).val = (exitMap c w a x.val,1) :=
  over _ _ _ _

def run : Stack (late h) a.initial where
  l := firstPart c w h
  r := lastPart c w a
  j := bridgeMark c w
  s := 1
  el := pe _ _ _
  er := pe _ _ _
  ej := me _ _
  left x := by
    change 0+((lift c w x.val).2:ℝ) ≤ 1
    rw [zero_add];exact (lift c w x.val).2.2.2
  right x := by
    change 1+1 ≤ 2+((changeBand c w a x.val).2:ℝ)
    linarith [(changeBand c w a x.val).2.2.1]
  endL x := by
    change stamp 0 (lift c w (late h x).val) = _
    rw [tip];simp [stamp,bridgeMark,mark]
  endR x := by
    change stamp 2 (changeBand c w a (a.initial x).val) = _
    rw [foot];norm_num [stamp,bridgeMark,mark]
  allL x t := by
    apply face _ _ _ 1 (tip c w h) (seam c w h) x
    change 0+((lift c w x.val).2:ℝ) = 1 at t
    exact Subtype.ext (by simpa using t : ((lift c w x.val).2:ℝ) = 1)
  allR x t := by
    apply face _ _ _ 0 (foot c w a) (entry c w a) x
    change 2+((changeBand c w a x.val).2:ℝ) = 1+1 at t
    exact Subtype.ext (show ((changeBand c w a x.val).2:ℝ) = 0 by linarith)

abbrev traceMap := (run c w h a).put
lemma mark₀ (x : O) : traceMap c w h a (lower h a x) = (x.val,0) := by
  change stamp 0 (lift c w (x.val,0)) = _
  rw [lower_fixed];simp [stamp]
lemma mark₃ (x : a.B) : traceMap c w h a (upper h a x) = (exitMap c w a x.val,3) := by
  change stamp 2 (changeBand c w a (x.val,1)) = _
  rw [over];norm_num [stamp]

lemma duration (p : stage h a) : (traceMap c w h a p).2 ∈ Icc (0:ℝ) 3 := by
  refine Bridge.casesJ (late h) a.initial
    (P:=fun q => (traceMap c w h a q).2 ∈ Icc (0:ℝ) 3) ?_ ?_ ?_ p
  · intro x
    rw [Stack.pl]
    let t := (lift c w x.val).2
    change 0+(t:ℝ) ∈ Icc (0:ℝ) 3
    constructor <;> linarith [t.2.1,t.2.2]
  · intro y
    rw [Stack.pr]
    let t := (changeBand c w a y.val).2
    change 2+(t:ℝ) ∈ Icc (0:ℝ) 3
    constructor <;> linarith [t.2.1,t.2.2]
  intro x t
  rw [Stack.pm]
  change 1+(t:ℝ) ∈ Icc (0:ℝ) 3
  constructor <;> linarith [t.2.1,t.2.2]

lemma upper_full (p : stage h a) (e : (traceMap c w h a p).2 = 3) : p ∈ range (upper h a) := by
  obtain ⟨x,rfl⟩ := (run c w h a).right_slice p (by
    change 1+1 ≤ (traceMap c w h a p).2;rw [e];norm_num)
  have f : (changeBand c w a x.val).2 = 1 := by
    rw [Stack.pr] at e
    change 2+((changeBand c w a x.val).2:ℝ) = 3 at e
    exact Subtype.ext (show ((changeBand c w a x.val).2:ℝ) = 1 by linarith)
  obtain ⟨q,rfl⟩ := face _ _ _ 1 (last c w a) (finish c w a) x f
  exact ⟨q,rfl⟩

end BK.Geo.Round
