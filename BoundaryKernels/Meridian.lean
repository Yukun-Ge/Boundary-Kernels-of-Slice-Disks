import BoundaryKernels.Feet

/-!
A collar covered by two simply connected pieces with two feet.
An actual crossing generates its whole fundamental group. No choice
of generator via an abstract isomorphism with the integers is needed.
-/
noncomputable section
open CategoryTheory
open scoped unitInterval
namespace BK.Geo.Grid
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V : Set X} {o : X}

theorem glue_label (τ : Frame o) {x y z : X} (p : Path x y) (q : Path y z) :
    label τ (p.trans q).toContinuousMap = label τ p.toContinuousMap * label τ q.toContinuousMap := by
  rw [label_path,label_path,label_path,route_trans,close_comp]

theorem unique_label [SimplyConnectedSpace Y] (f : C(Y,X)) (τ : Frame o) {x y : Y}
    (p q : Path x y) : label τ (f.comp p.toContinuousMap) = label τ (f.comp q.toContinuousMap) := by
  have h : route p = route q := Quotient.sound (SimplyConnectedSpace.paths_homotopic p q)
  rw [label_via,label_via,h]

theorem connected_join (D : OpenPair U V) (p : ↥(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V] : PathConnectedSpace X := by
  have walk (x : X) : Joined p.val x := by
    rcases D.union x with h|h
    · exact ⟨(PathConnectedSpace.somePath (lhs U V p) (⟨x,h⟩ : U)).map (inc U).continuous⟩
    · exact ⟨(PathConnectedSpace.somePath (rhs U V p) (⟨x,h⟩ : V)).map (inc V).continuous⟩
  exact ⟨⟨p.val⟩,fun x y => (walk x).symm.trans (walk y)⟩

namespace Crossing
variable (c : Crossing U V) (D : OpenPair U V)
variable [SimplyConnectedSpace U] [SimplyConnectedSpace V]

open Classical in
def rays : Frame c.start.val := fun x =>
  if h : x ∈ U then travel (inc U) (based (lhs U V c.start) ⟨x,h⟩)
  else travel (inc V) (based (rhs U V c.start) ⟨x,(D.union x).resolve_left h⟩)

theorem rays_left (u : U) :
    c.rays D (inc U u) = travel (inc U) (based (lhs U V c.start) u) := by
  unfold rays
  rw [dif_pos (show inc U u ∈ U from u.property)]
  rfl

theorem rays_unit : c.rays D c.start.val = 𝟙 _ :=
  via_at (inc U) (based (lhs U V c.start)) (c.rays D) (c.rays_left D) (based_at _)

theorem trivial_on_left (p : C(I,U)) :
    label (c.rays D) ((inc U).comp p) = 1 := by
  have e := via (inc U) (based (lhs U V c.start)) (c.rays D) (c.rays_left D) p
  have h : label (based (lhs U V c.start)) p = 1 :=
    @Subsingleton.elim (Path.Homotopic.Quotient (lhs U V c.start) (lhs U V c.start)) _ _ _
  rw [e,h,map_one]

def ray (v : V) := PathConnectedSpace.somePath (rhs U V c.start) v

def offset (v : V) : Pi1 c.start.val :=
  label (c.rays D) ((inc V).comp (c.ray v).toContinuousMap)

theorem step {a b : V} (p : Path a b) :
    c.offset D a * label (c.rays D) ((inc V).comp p.toContinuousMap) = c.offset D b := by
  have e := unique_label (inc V) (c.rays D) ((c.ray a).trans p) (c.ray b)
  rw [label_via,route_trans,travel_trans,close_comp,← label_via,← label_via] at e
  exact e

theorem offset_outside (v : V) (h : v.val ∉ U) : c.offset D v = 1 := by
  rw [offset,label_via]
  change c.rays D c.start.val ≫ travel (inc V) (route (c.ray v)) ≫
    Groupoid.inv (c.rays D v.val) = 𝟙 _
  rw [c.rays_unit D, Category.id_comp]
  have hv : c.rays D v.val = travel (inc V) (route (c.ray v)) := by
    unfold rays
    rw [dif_neg h]
    have eq : based (rhs U V c.start) v = route (c.ray v) :=
      @Subsingleton.elim (Path.Homotopic.Quotient (rhs U V c.start) v) _ _ _
    rw [eq]
  rw [hv, Groupoid.comp_inv]

theorem offset_zero : c.offset D (rhs U V c.start) = 1 := by
  rw [offset,unique_label _ _ _ (Path.refl (rhs U V c.start))]
  exact label_const _ _

theorem offset_one : c.offset D (rhs U V c.finish) = c.generator := by
  have e := label_loop (c.rays D) (c.rays_unit D) c.circuit
  unfold circuit at e
  rw [glue_label] at e
  have hl := c.trivial_on_left D c.oldArc.symm.toContinuousMap
  change label (c.rays D) ((inc V).comp c.newArc.toContinuousMap) *
    label (c.rays D) ((inc U).comp c.oldArc.symm.toContinuousMap) = c.generator at e
  rw [hl,mul_one] at e
  exact (unique_label _ _ _ c.newArc).trans e

theorem offset_seam (z : ↥(U ∩ V)) :
    c.offset D (rhs U V z) = c.offset D (rhs U V (c.feet.root (c.feet.side z))) := by
  have h := c.step D ((c.feet.leg z).map (rhs U V).continuous)
  have he : label (c.rays D)
      ((inc V).comp ((c.feet.leg z).map (rhs U V).continuous).toContinuousMap) = 1 :=
    c.trivial_on_left D ((lhs U V).comp (c.feet.leg z).toContinuousMap)
  rw [he,mul_one] at h
  exact h.symm

theorem offset_mem (v : V) : c.offset D v ∈ Subgroup.zpowers c.generator := by
  by_cases hv : v.val ∈ U
  · let t : ↥(U ∩ V) := ⟨v.val,hv,v.property⟩
    change c.offset D (rhs U V t) ∈ _
    rw [offset_seam]
    cases c.feet.side t
    · rw [c.offset_zero]
      exact Subgroup.one_mem _
    · rw [c.offset_one]
      exact Subgroup.mem_zpowers _
  · rw [offset_outside _ _ _ hv]
    exact Subgroup.one_mem _

theorem right_mem (p : C(I,V)) :
    label (c.rays D) ((inc V).comp p) ∈ Subgroup.zpowers c.generator := by
  have e := eq_inv_mul_iff_mul_eq.mpr (c.step D (raw p))
  exact e.symm ▸ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (c.offset_mem D (p 0)))
    (c.offset_mem D (p 1)))

include D in
theorem cyclic (a : Pi1 c.start.val) : ∃ n : ℤ, a = c.generator ^ n := by
  obtain ⟨p,rfl⟩ := loop_rep a
  let K := Subgroup.zpowers c.generator
  have h : label (c.rays D) (part p.toContinuousMap 0 1) ∈ K := by
    apply D.atlas.chain p.toContinuousMap
      (fun s t => label (c.rays D) (part p.toContinuousMap s t) ∈ K)
    · rw [part_point,label_const]; exact K.one_mem
    intro s t hst hs ih
    rw [← label_split _ _ 0 s t]
    apply K.mul_mem ih
    obtain ⟨i,hi⟩ := hs
    cases i
    · let q := into (U := U) (part p.toContinuousMap s t) (fun r => hi _ (between hst r))
      exact (c.trivial_on_left D q).symm ▸ K.one_mem
    · let q := into (U := V) (part p.toContinuousMap s t) (fun r => hi _ (between hst r))
      exact c.right_mem D q
  rw [part_all,label_loop _ (c.rays_unit D)] at h
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h
  exact ⟨n,hn.symm⟩

end Crossing
end BK.Geo.Grid

