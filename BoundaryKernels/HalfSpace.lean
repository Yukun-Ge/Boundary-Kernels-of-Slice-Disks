import BoundaryKernels.MovieSlices

/-! An actual cap in the upper half-space. The cap input is a subset
and its time-zero trace. Neither disk recognition nor a collar is
silently built into the definition of a fundamental group. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
structure Cap (O : Set E) where
  core : Set W
  trace : ∀ x, (x,0) ∉ core ↔ x ∈ O

namespace Cap
variable {O : Set E} (D : Cap O)
def openPart : Set W := {x | 0 ≤ x.2 ∧ x ∉ D.core}
def initial : C(↥O,↥D.openPart) where
  toFun x := ⟨(x.val,0),le_rfl,(D.trace _).mpr x.property⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
def Collared : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x t, 0 ≤ t → t ≤ ε → ((x,t) ∉ D.core ↔ x ∈ O)
def flip : W ≃ₜ W where
  toFun x := (x.1,-1-x.2)
  invFun x := (x.1,-1-x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def inverted : C(↥D.openPart,W) :=
  ⟨fun x => flip x.val,flip.continuous.comp continuous_subtype_val⟩
lemma fin (x : D.openPart) (e : (D.inverted x).2 = -1) : x ∈ range D.initial := by
  change -1-x.val.2 = -1 at e
  have k : (x.val.1,(0:ℝ)) = x.val := Prod.ext rfl (by dsimp;linarith)
  have g : (x.val.1,0) ∉ D.core := by rw [k];exact x.property.2
  exact ⟨⟨_,(D.trace _).mp g⟩,Subtype.ext k⟩
end Cap

variable (c : Size) (w : Width) {O : Set E} (h : Old O) (a : Box (space O)) (D : Cap O)

def glueCap : Stack D.initial (capMap c w h a) where
  l := D.inverted
  r := ⟨fun x => reflect x.val,reflect.continuous.comp continuous_subtype_val⟩
  j := ⟨Subtype.val,continuous_subtype_val⟩
  s := -1
  el := Cap.flip.isEmbedding.comp IsEmbedding.subtypeVal
  er := reflect.isEmbedding.comp IsEmbedding.subtypeVal
  ej := IsEmbedding.subtypeVal
  left x := sub_le_self _ x.property.1
  right x := by
    change -1+1 ≤ 7-x.val.2
    linarith [(whole_time c w h a x.property).2]
  endL k := by change (k.val,-1-(0:ℝ)) = (k.val,-1);simp
  endR k := by change (k.val,(7:ℝ)-7) = (k.val,-1+1);norm_num
  allL := D.fin
  allR x hx := by
    change 7-x.val.2 = -1+1 at hx
    have k : (x.val.1,(7:ℝ)) = x.val := Prod.ext rfl (by dsimp;linarith)
    have g : (x.val.1,7) ∈ screen c w h a := by rw [k];exact x.property
    exact ⟨⟨_,(cap_slice c w h a _).mp g⟩,Subtype.ext k⟩

def embedCap := reflect ∘ (glueCap c w h a D).put
def exterior : Set W := range (embedCap c w h a D)
lemma embedCap_ok : IsEmbedding (embedCap c w h a D) :=
  reflect.isEmbedding.comp (glueCap c w h a D).embedded
def unfoldCap : filled c w h a D.initial ≃ₜ exterior c w h a D := (embedCap_ok c w h a D).toHomeomorph

lemma range_flip (p : W) : p ∈ exterior c w h a D ↔ reflect p ∈ range (glueCap c w h a D).put := by
  have e : reflect (reflect p) = p := reflect.symm_apply_apply p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q,(reflect.symm_apply_apply _).symm⟩
  rintro ⟨q,k⟩
  exact ⟨q,(congrArg reflect k).trans e⟩

lemma before_cap {p : W} (u : p.2 ≤ 7) : p ∈ exterior c w h a D ↔ p ∈ screen c w h a := by
  have k : (glueCap c w h a D).s+1 ≤ (reflect p).2 := show -1+1 ≤ 7-p.2 by linarith
  rw [range_flip,(glueCap c w h a D).late_iff k]
  constructor
  · rintro ⟨q,e⟩;exact (reflect.injective (show reflect q.val = reflect p from e)) ▸ q.property
  intro e;exact ⟨⟨p,e⟩,rfl⟩

lemma cap_join (x : E) {t : ℝ} (e : t ∈ Icc (7:ℝ) 8) :
    (x,t) ∈ exterior c w h a D ↔ x ∈ O := by
  have j : (reflect (x,t)).2 ∈ Icc (glueCap c w h a D).s ((glueCap c w h a D).s+1) := by
    change 7-t ∈ Icc (-1:ℝ) (-1+1)
    constructor <;> linarith [e.1,e.2]
  rw [range_flip,(glueCap c w h a D).gap_iff j]
  exact ⟨fun ⟨p,hp⟩ => (show p.val = x from hp) ▸ p.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

lemma after_cap (x : E) {t : ℝ} (e : 8 ≤ t) :
    (x,t) ∈ exterior c w h a D ↔ (x,t-8) ∉ D.core := by
  have j : (reflect (x,t)).2 ≤ (glueCap c w h a D).s := show 7-t ≤ -1 by linarith
  rw [range_flip,(glueCap c w h a D).early_iff j]
  have k : Cap.flip (x,t-8) = reflect (x,t) := by
    refine Prod.ext rfl ?_
    change -1-(t-8) = 7-t
    ring
  constructor
  · rintro ⟨q,u⟩
    have v := Cap.flip.injective (show Cap.flip q.val = Cap.flip (x,t-8) from u.trans k.symm)
    rw [←v]
    exact q.property.2
  intro n
  exact ⟨⟨(x,t-8),by dsimp;linarith,n⟩,k⟩

lemma cap_collar (d : D.Collared) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x t, 7 ≤ t → t ≤ 8+ε → ((x,t) ∈ exterior c w h a D ↔ x ∈ O) := by
  obtain ⟨ε,p,k⟩ := d
  refine ⟨ε,p,fun x t g f => ?_⟩
  rcases le_total t 8 with m|m
  · exact cap_join c w h a D x ⟨g,m⟩
  rw [after_cap c w h a D x m]
  exact k _ _ (by linarith) (by linarith)

lemma input (x : E) : (x,0) ∈ exterior c w h a D ↔ x ∈ O :=
  (before_cap c w h a D (p:=(x,0)) (by norm_num)).trans (free_slice c w h a x)
def inclusion : C(↥O,↥(exterior c w h a D)) where
  toFun x := ⟨(x.val,0),(input c w h a D _).mpr x.property⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

lemma exposed_eq (x : O) : unfoldCap c w h a D (exposed c w h a D.initial x) =
    inclusion c w h a D x := by
  apply Subtype.ext
  change reflect ((glueCap c w h a D).put (Bridge.R _ _ (zeroMap c w h a x))) = (x.val,0)
  rw [Stack.pr]
  exact reflect.symm_apply_apply _

variable {d : ℝ} (j : Fusion.Gap (space O) d)
abbrev trueArrow := induced (inclusion c w h a D) (anchorOld h j)
theorem compare_cap : Same (arrow c w h a D.initial j) (trueArrow c w h a D j) := by
  let e := unfoldCap c w h a D
  let x := anchorOld h j
  let z := exposed c w h a D.initial
  have he : (e : C(filled c w h a D.initial,↥(exterior c w h a D))).comp z =
      inclusion c w h a D := ContinuousMap.ext (exposed_eq c w h a D)
  let r := jump (congrArg (fun u : C(↥O,↥(exterior c w h a D)) => u x) he)
  let f := MulEquiv.ofBijective _ (homeo_bij e (z x))
  refine ⟨f.trans (along r).symm,fun t => ?_⟩
  rw [MulEquiv.trans_apply]
  exact (along r).symm_apply_eq.mpr ((induced_comp z (e : C(filled c w h a D.initial,
    ↥(exterior c w h a D))) x t).symm.trans (coincide he x t).symm)
end BK.Geo.Round
