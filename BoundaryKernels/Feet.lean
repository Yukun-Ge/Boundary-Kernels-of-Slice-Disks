import BoundaryKernels.VanKampen

/-! Two contractible feet and two joining arcs. The cycle starts
in the second patch and comes back through the first one. -/
noncomputable section
open scoped unitInterval
open CategoryTheory
namespace BK.Geo.Grid
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group F]
  {U V : Set X}

/-- A strong deformation of a space to two specified points, one on each foot. -/
structure Feet (Y : Type) [TopologicalSpace Y] where
  root : Bool → Y
  side : C(Y,Bool)
  mark : ∀ i, side (root i) = i
  sweep : C(I × Y,Y)
  start : ∀ t, sweep (0,t) = root (side t)
  finish : ∀ t, sweep (1,t) = t
  fixed : ∀ s i, sweep (s,root i) = root i

namespace Feet
variable (e : Feet Y)

def leg (t : Y) : Path (e.root (e.side t)) t :=
  ⟨⟨fun s => e.sweep (s,t),by fun_prop⟩,e.start t,e.finish t⟩

theorem same (p : C(I,Y)) (t : I) : e.side (p t) = e.side (p 0) :=
  isPreconnected_univ.constant (e.side.continuous.comp p.continuous).continuousOn
    (Set.mem_univ t) (Set.mem_univ 0)

theorem slide (f : C(Y,X)) (v : Rule X F) (p : C(I,Y)) :
    v.val (f.comp (e.leg (p 0)).toContinuousMap) * v.val (f.comp p) =
    v.val (f.comp (e.leg (p 1)).toContinuousMap) := by
  let H : C(I × I,X) := ⟨fun st => f (e.sweep (st.1,p st.2)),by fun_prop⟩
  have h0 : row H 0 = ContinuousMap.const I (f (e.root (e.side (p 0)))) := by
    apply ContinuousMap.ext
    intro t
    change f (e.sweep (0,p t)) = f (e.root (e.side (p 0)))
    rw [e.start,e.same p t]
  have h1 : row H 1 = f.comp p := ContinuousMap.ext fun t => congrArg f (e.finish (p t))
  have h := v.flat H
  rw [h0,v.point,one_mul,h1] at h
  exact h.symm

def move (f : X ≃ₜ Y) : Feet X where
  root i := f.symm (e.root i)
  side := e.side.comp (f : C(X,Y))
  mark i := by simp [e.mark]
  sweep := ⟨fun st => f.symm (e.sweep (st.1,f st.2)),by fun_prop⟩
  start t := congrArg f.symm (e.start (f t))
  finish t := (congrArg f.symm (e.finish (f t))).trans (f.symm_apply_apply _)
  fixed s i := by
    change f.symm (e.sweep (s,f (f.symm (e.root i)))) = _
    rw [f.apply_symm_apply,e.fixed]

/-- A product of intervals provides the deformation by scaling each coordinate. -/
def cubes (n : ℕ) : Feet (Bool × (Fin n → I)) where
  root i := (i,fun _ => 0)
  side := ⟨Prod.fst,continuous_fst⟩
  mark _ := rfl
  sweep := ⟨fun st => (st.2.1,fun i => st.1 * st.2.2 i),by
    apply continuous_snd.fst.prodMk
    apply continuous_pi
    intro i
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd))) _⟩
  start t := Prod.ext rfl (funext fun _ => zero_mul _)
  finish t := Prod.ext rfl (funext fun _ => one_mul _)
  fixed s i := Prod.ext rfl (funext fun _ => mul_zero _)
end Feet

structure Crossing (U V : Set X) where
  feet : Feet (↥(U ∩ V))
  oldArc : Path (lhs U V (feet.root false)) (lhs U V (feet.root true))
  newArc : Path (rhs U V (feet.root false)) (rhs U V (feet.root true))

namespace Crossing
variable (c : Crossing U V)
abbrev start := c.feet.root false
abbrev finish := c.feet.root true

def circuit : Path c.start.val c.start.val :=
  (c.newArc.map (inc V).continuous).trans (c.oldArc.symm.map (inc U).continuous)

def generator : Pi1 c.start.val := loop c.circuit

def bias (d : F) (i : Bool) : F := if i then d else 1

def adjust (v : Rule U F) (d : F) (t : ↥(U ∩ V)) : F :=
  bias d (c.feet.side t) * v.val ((lhs U V).comp (c.feet.leg t).toContinuousMap)

open Classical in
def voltage (v : Rule U F) (d : F) (x : X) : F :=
  if h : x ∈ U ∩ V then c.adjust v d ⟨x,h⟩ else 1

theorem seam_value (v : Rule U F) (d : F) (t : ↥(U ∩ V)) :
    c.voltage v d t.val = c.adjust v d t := by
  unfold voltage
  rw [dif_pos t.property]

theorem root_value (v : Rule U F) (d : F) (i : Bool) :
    c.voltage v d (c.feet.root i).val = bias d i := by
  have h : (lhs U V).comp (c.feet.leg (c.feet.root i)).toContinuousMap =
      ContinuousMap.const I (lhs U V (c.feet.root i)) :=
    ContinuousMap.ext fun t => congrArg (lhs U V) (c.feet.fixed t i)
  rw [c.seam_value,adjust,h,v.point,mul_one,c.feet.mark]

theorem overlap (v : Rule U F) (d : F) : Join.Agree v (c.voltage v d) V := by
  intro p hp
  let q : C(I,↥(U ∩ V)) :=
    ⟨fun t => ⟨(p t).val,(p t).property,hp t⟩,
      (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  change v.val ((lhs U V).comp q) =
    (c.voltage v d (q 0).val)⁻¹ * c.voltage v d (q 1).val
  rw [c.seam_value,c.seam_value,eq_inv_mul_iff_mul_eq,adjust,adjust,mul_assoc,
    c.feet.slide (lhs U V) v q,congrArg (bias d) (c.feet.same q 1)]

/-- A crossing of a geometric two-foot attachment receives an arbitrary
value in every target group, while all old loop values are preserved. -/
theorem birth (D : OpenPair U V) [PathConnectedSpace U] :
    Birth (out c.start) c.generator := by
  intro G _ f t
  let τ := based (lhs U V c.start)
  let v := readFrame τ f
  let d := t * (v.val c.oldArc.symm.toContinuousMap)⁻¹
  obtain ⟨q,w,hq,hw,hu,hv⟩ := extend_rule D τ (based_at _) f _ (c.overlap v d)
  refine ⟨q,hq,?_⟩
  rw [hw]
  change w.total c.circuit.toContinuousMap = t
  rw [circuit,w.trans]
  change w.total ((inc V).comp c.newArc.toContinuousMap) *
    w.total ((inc U).comp c.oldArc.symm.toContinuousMap) = t
  rw [hv,hu]
  change (c.voltage v d (c.newArc 0).val)⁻¹ * c.voltage v d (c.newArc 1).val *
    v.val c.oldArc.symm.toContinuousMap = t
  rw [c.newArc.source,c.newArc.target]
  change (c.voltage v d (c.feet.root false).val)⁻¹ *
    c.voltage v d (c.feet.root true).val * _ = _
  rw [c.root_value,c.root_value]
  change (1 : G)⁻¹ * (t * (v.val c.oldArc.symm.toContinuousMap)⁻¹) *
    v.val c.oldArc.symm.toContinuousMap = t
  rw [inv_one,one_mul,inv_mul_cancel_right]

end Crossing
end BK.Geo.Grid

