import BoundaryKernels.AtTime
import BoundaryKernels.NewCircle

/-! An actual complement in three-space times the closed unit interval.
Delete the old link throughout, the filled rectangle at the critical
level and its boundary from that level onwards. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

def scene : Cut.Step E where
  A := O
  B := space O
  Z := oldSlit O
  za _ a := a.1
  zb _ a := ⟨a.1,Or.inl a.2⟩
  op := h.op.inter clear_open

def clearHomeo (O : Set E) : ↥(U O) ≃ₜ oldSlit O where
  toFun x := ⟨x.val.val,x.val.property.1,x.property⟩
  invFun y := ⟨⟨y.val,y.property.1,Or.inl y.property.2⟩,y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev ext := Cut.body (scene h)
abbrev early := Cut.beginAt (scene h)
abbrev late := Cut.endAt (scene h)

theorem formula (x : E) (t : I) :
    (x,t) ∈ ext h ↔ x ∈ O ∧
      ((t:ℝ) < 1/2 ∨ Clear x ∨ (1/2 < (t:ℝ) ∧ In x)) := by
  change (x ∈ O ∧ Clear x) ∨ ((t:ℝ) < 1/2 ∧ x ∈ O) ∨
    (1/2 < (t:ℝ) ∧ x ∈ O ∧ (Clear x ∨ In x)) ↔ _
  tauto

abbrev born := induced (late h) (o h j).val
abbrev original := induced (early h) (forget O (o h j))

variable [PathConnectedSpace O]

include j in
theorem connected_ext : PathConnectedSpace (ext h) := by
  letI : PathConnectedSpace (scene h).A := inferInstanceAs (PathConnectedSpace O)
  letI : PathConnectedSpace (scene h).B := pc_new h j
  exact Cut.connected _ (clearHomeo O (o h j))

theorem event :
    Function.Bijective (born h j) ∧
    ∃ d : Pi1 (early h (forget O (o h j))) ≃* Pi1 (late h (o h j).val),
      ∀ t, d (original h j (induced (forget O) (o h j) t)) = born h j (add h j t) := by
  letI := pc h
  letI : PathConnectedSpace (scene h).A := inferInstanceAs (PathConnectedSpace O)
  letI : PathConnectedSpace (scene h).B := pc_new h j
  letI : PathConnectedSpace (scene h).Z :=
    (clearHomeo O).surjective.pathConnectedSpace (clearHomeo O).continuous
  let x := o h j
  let a := (clearHomeo O : C(↥(U O),oldSlit O))
  have u : Function.Bijective (induced (Cut.old (scene h)) (a x)) := by
    have e : induced (forget O) x =
        (induced (Cut.old (scene h)) (a x)).comp (induced a x) :=
      MonoidHom.ext (induced_comp a (Cut.old (scene h)) x)
    have b := unchanged h x
    rw [e] at b
    exact (Function.Bijective.of_comp_iff _ (homeo_bij (clearHomeo O) x)).mp b
  obtain ⟨hs,f,hf⟩ := Cut.birth (scene h) (a x) u
  refine ⟨hs,f,fun t => ?_⟩
  have h1 : induced (forget O) x t =
      induced (Cut.old (scene h)) (a x) (induced a x t) := induced_comp a (Cut.old (scene h)) x t
  have h2 : add h j t = induced (Cut.new (scene h)) (a x) (induced a x t) :=
    induced_comp a (Cut.new (scene h)) x t
  exact (congrArg (fun b => f (original h j b)) h1).trans
    ((hf _).trans (congrArg (born h j) h2.symm))

theorem free_trace : Function.Bijective ((born h j).comp (identify h j)) :=
  (event h j).1.comp (free_product h j)
end BK.Geo.Split
