import BoundaryKernels.Expansion

/-! A band with straight product coordinates. Its embedded square is
removed at critical time. At the top only the long edges remain, in
place of the two short edges. The exterior is a literal subset of X × I. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cuff
open Grid Arc Split

open Topology
def tile : Set E := {v | v.1.1 ∈ Icc (-1) 1 ∧ v.1.2 = 0 ∧ v.2 ∈ Icc (-1) 1}
theorem compact : IsCompact tile := by
  have eq : tile = (Icc (-1) 1 ×ˢ ({0} : Set ℝ)) ×ˢ Icc (-1) 1 := by
    ext v; simp only [tile,mem_setOf_eq,mem_prod,mem_singleton_iff,and_assoc]
  rw [eq]
  exact (isCompact_Icc.prod isCompact_singleton).prod isCompact_Icc

def swap : E ≃ₜ E where
  toFun x := ((x.2,x.1.2),x.1.1)
  invFun x := ((x.2,x.1.2),x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X}
structure Box (A : Set X) where
  q : E → X
  emb : IsOpenEmbedding q
  op : IsOpen A
  links : ∀ p, q p ∈ A ↔ miss p ∨ Thin p.1.1

namespace Box
variable (a : Box A)
def Z := A \ a.q '' tile
def B := a.Z ∪ a.q '' slab
theorem opened : IsOpen a.Z := a.op.sdiff (compact.image a.emb.continuous).isClosed
omit [T2Space X] in
theorem imageQ (T : Set E) (p : E) : a.q p ∈ a.q '' T ↔ p ∈ T := by
  constructor
  · rintro ⟨x,hx,e⟩
    exact a.emb.injective e ▸ hx
  · exact mem_image_of_mem _
omit [T2Space X] in
theorem localZ (p : E) : a.q p ∈ a.Z ↔ miss p ∨ (Thin p.1.1 ∧ Wide p.2) := by
  rw [Z,mem_diff,a.links,a.imageQ]
  simp only [tile,mem_setOf_eq,mem_Icc,miss,Thin,Wide]
  constructor
  · rintro ⟨h,g⟩
    rcases h with h|h
    · exact Or.inl h
    by_cases e : p.1.2 = 0
    · have k : ¬(-1 ≤ p.2 ∧ p.2 ≤ 1) := fun x => g ⟨⟨h.1.le,h.2.le⟩,e,x⟩
      exact Or.inr ⟨h,by simpa only [not_and_or,not_le] using k⟩
    exact Or.inl (Or.inl e)
  · rintro (h|⟨h,v⟩)
    · refine ⟨Or.inl h,?_⟩
      rintro ⟨⟨l,r⟩,e,_⟩
      rcases h with h|h|h
      · exact h e
      · linarith
      · linarith
    · refine ⟨Or.inr h,?_⟩
      rintro ⟨_,_,l,r⟩
      rcases v with v|v <;> linarith

theorem apartWide {x : ℝ} (h : Thin x) : ¬ Wide x := by
  rintro (e|e) <;> linarith [h.1,h.2]

def after : Expansion a.Z a.B where
  q := a.q
  emb := a.emb
  op := a.opened
  cover := rfl
  common p h := by
    rw [a.localZ]
    exact ⟨fun t => t.elim id (fun e => False.elim (apartWide h e.2)),Or.inl⟩

def before : Expansion a.Z A where
  q := a.q ∘ swap
  emb := a.emb.comp swap.isOpenEmbedding
  op := a.opened
  cover := by
    ext x
    constructor
    · intro h
      by_cases e : x ∈ a.q '' tile
      · obtain ⟨p,hp,rfl⟩ := e
        right
        have b : ¬ miss p := by
          rintro (v|v|v)
          · exact v hp.2.1
          · exact not_lt.mpr hp.1.1 v
          · exact not_lt.mpr hp.1.2 v
        exact ⟨swap p,((a.links p).mp h).resolve_left b,rfl⟩
      exact Or.inl ⟨h,e⟩
    · rintro (h|⟨p,hp,rfl⟩)
      · exact h.1
      exact (a.links _).mpr (Or.inr hp)
  common p h := by
    rw [Function.comp_apply,a.localZ]
    change ((p.1.2 ≠ 0 ∨ Wide p.2) ∨ (Thin p.2 ∧ Wide p.1.1)) ↔ p.1.2 ≠ 0 ∨ Wide p.1.1
    have z := apartWide h
    change Thin p.2 at h
    tauto

def step : Cut.Step X := ⟨A,a.B,a.Z,a.before.sub,a.after.sub,a.opened⟩
abbrev exterior := Cut.body a.step
abbrev initial := Cut.beginAt a.step
abbrev final := Cut.endAt a.step
abbrev x := a.after.edge start
abbrev bottom := a.before.direct a.x
abbrev top := a.after.direct a.x
abbrev contour := a.before.direct.comp a.after.edge
abbrev rel := induced a.contour start around

omit [T2Space X] in
theorem localB (p : E) : a.q p ∈ a.B ↔ miss p ∨ (Thin p.1.1 ∧ Wide p.2) ∨ Thin p.2 := by
  rw [B,mem_union,a.localZ,a.imageQ,or_assoc]; rfl

theorem handle [PathConnectedSpace A] :
    PathConnectedSpace a.exterior ∧ PathConnectedSpace a.B ∧
    Saddle (induced a.initial a.bottom) a.rel ∧ Function.Surjective (induced a.final a.top) := by
  letI : PathConnectedSpace a.Z := a.before.down
  letI : PathConnectedSpace a.B := a.after.up
  letI : PathConnectedSpace a.step.A := inferInstanceAs (PathConnectedSpace A)
  letI : PathConnectedSpace a.step.B := inferInstanceAs (PathConnectedSpace a.B)
  letI : PathConnectedSpace a.step.Z := inferInstanceAs (PathConnectedSpace a.Z)
  refine ⟨Cut.connected a.step a.x,a.after.up,?_,Cut.outgoing a.step a.x (a.before.surj a.x)⟩
  have H := Cut.saddle a.step a.x _ a.after.fill
  have e : a.rel = induced a.before.direct a.x (induced a.after.edge start around) :=
    induced_comp a.after.edge a.before.direct start around
  rw [e]
  exact H
end Box
end BK.Geo.Cuff
