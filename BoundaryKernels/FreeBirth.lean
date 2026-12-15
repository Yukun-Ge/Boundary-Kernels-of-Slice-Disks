import BoundaryKernels.Attaching

/-! Uniqueness in the disconnected-intersection gluing problem. The old
patch is only path connected. Its fundamental group can be arbitrary. -/
noncomputable section
open CategoryTheory
open scoped unitInterval
namespace BK.Geo.Grid
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V : Set X}
namespace Crossing.Free
variable (c : Crossing U V) (D : OpenPair U V)
variable [PathConnectedSpace U] [SimplyConnectedSpace V]

open Classical in
def rays : Frame c.start.val := fun x =>
  if h : x ∈ U then travel (inc U) (based (lhs U V c.start) ⟨x,h⟩)
  else travel (inc V) (based (rhs U V c.start) ⟨x,(D.union x).resolve_left h⟩)

theorem rays_left (u : U) :
    (rays c D) (inc U u) = travel (inc U) (based (lhs U V c.start) u) := by
  unfold rays
  rw [dif_pos (show inc U u ∈ U from u.property)]
  rfl

theorem rays_unit : (rays c D) c.start.val = 𝟙 _ :=
  via_at (inc U) (based (lhs U V c.start)) (rays c D) (rays_left c D) (based_at _)

def ray (v : V) := PathConnectedSpace.somePath (rhs U V c.start) v

def offset (v : V) : Pi1 c.start.val :=
  label (rays c D) ((inc V).comp (ray c v).toContinuousMap)

theorem step {a b : V} (p : Path a b) :
    (offset c D) a * label (rays c D) ((inc V).comp p.toContinuousMap) = (offset c D) b := by
  have e := unique_label (inc V) (rays c D) ((ray c a).trans p) (ray c b)
  rw [label_via,route_trans,travel_trans,close_comp,← label_via,← label_via] at e
  exact e

theorem offset_outside (v : V) (h : v.val ∉ U) : (offset c D) v = 1 := by
  rw [offset,label_via]
  change (rays c D) c.start.val ≫ travel (inc V) (route (ray c v)) ≫
    Groupoid.inv ((rays c D) v.val) = 𝟙 _
  rw [(rays_unit c D), Category.id_comp]
  have hv : (rays c D) v.val = travel (inc V) (route (ray c v)) := by
    unfold rays
    rw [dif_neg h]
    have eq : based (rhs U V c.start) v = route (ray c v) :=
      @Subsingleton.elim (Path.Homotopic.Quotient (rhs U V c.start) v) _ _ _
    rw [eq]
  rw [hv, Groupoid.comp_inv]

theorem offset_zero : (offset c D) (rhs U V c.start) = 1 := by
  rw [offset,unique_label _ _ _ (Path.refl (rhs U V c.start))]
  exact label_const _ _

variable {F : Type} [Group F] (f g : Pi1 c.start.val →* F)
  (hu : f.comp (out c.start) = g.comp (out c.start)) (hx : f c.generator = g c.generator)

include hu in
theorem on_left (p : C(I,U)) :
    f (label (rays c D) ((inc U).comp p)) = g (label (rays c D) ((inc U).comp p)) := by
  rw [via (inc U) (based (lhs U V c.start)) (rays c D) (rays_left c D) p]
  exact DFunLike.congr_fun hu _

include hu hx in
theorem finish_equal : f (offset c D (rhs U V c.finish)) = g (offset c D (rhs U V c.finish)) := by
  have e := label_loop (rays c D) (rays_unit c D) c.circuit
  rw [Crossing.circuit,glue_label] at e
  change label (rays c D) ((inc V).comp c.newArc.toContinuousMap) *
    label (rays c D) ((inc U).comp c.oldArc.symm.toContinuousMap) = c.generator at e
  rw [unique_label _ _ c.newArc (ray c (rhs U V c.finish))] at e
  rw [←e,map_mul,map_mul,on_left c D f g hu] at hx
  exact mul_right_cancel hx

include hu hx in
theorem offset_equal (v : V) : f (offset c D v) = g (offset c D v) := by
  by_cases hv : v.val ∈ U
  · let z : ↥(U ∩ V) := ⟨v.val,hv,v.property⟩
    change f (offset c D (rhs U V z)) = g (offset c D (rhs U V z))
    rw [← step c D ((c.feet.leg z).map (rhs U V).continuous),map_mul,map_mul]
    congr 1
    · cases c.feet.side z
      · rw [offset_zero c D,map_one,map_one]
      · exact finish_equal c D f g hu hx
    · exact on_left c D f g hu ((lhs U V).comp (c.feet.leg z).toContinuousMap)
  · rw [offset_outside c D v hv,map_one,map_one]

include hu hx in
theorem on_right (p : C(I,V)) :
    f (label (rays c D) ((inc V).comp p)) = g (label (rays c D) ((inc V).comp p)) := by
  have e := eq_inv_mul_iff_mul_eq.mpr (step c D (raw p))
  change f (label _ ((inc V).comp (raw p).toContinuousMap)) =
    g (label _ ((inc V).comp (raw p).toContinuousMap))
  rw [e,map_mul,map_mul,map_inv,map_inv,offset_equal c D f g hu hx,offset_equal c D f g hu hx]

include D hu hx in
theorem unique : f = g := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p,rfl⟩ := loop_rep a
  let τ := rays c D
  have h : f (label τ (part p.toContinuousMap 0 1)) = g (label τ (part p.toContinuousMap 0 1)) := by
    apply D.atlas.chain p.toContinuousMap
      (fun s t => f (label τ (part p.toContinuousMap s t)) = g (label τ (part p.toContinuousMap s t)))
    · rw [part_point,label_const,map_one,map_one]
    intro l r hl hs ih
    rw [← label_split _ _ 0 l r,map_mul,map_mul,ih]
    apply congrArg
    obtain ⟨i,hi⟩ := hs
    cases i
    · exact on_left c D f g hu (into (U := U) (part p.toContinuousMap l r)
        (fun u => hi _ (between hl u)))
    · exact on_right c D f g hu hx (into (U := V) (part p.toContinuousMap l r)
        (fun u => hi _ (between hl u)))
  rwa [part_all,label_loop τ (rays_unit c D)] at h
end Crossing.Free

def Determines {B P : Type} [Group B] [Group P] (u : B →* P) (x : P) :=
  ∀ (F : Type) [Group F] (f g : P →* F), f.comp u = g.comp u → f x = g x → f = g

theorem Step.determines (s : Step Y X) (y : Y) (c : Crossing s.U s.V)
    (δ : Path (s.collar.core y) (lhs s.U s.V c.start)) (disk : SimplyConnectedSpace s.V) :
    Determines (induced s.arrow y) (s.fresh y c δ) := by
  letI := s.old
  intro F _ f g hu hx
  let e := s.collar.target y c.start δ
  let d := s.collar.source y c.start δ
  have he : f.comp e.symm.toMonoidHom = g.comp e.symm.toMonoidHom := by
    apply Crossing.Free.unique c s.D _ _ _ hx
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := d.surjective z
    have h : e.symm (out c.start (d a)) = induced s.arrow y a :=
      e.symm_apply_eq.mpr (s.collar.commute y c.start δ a).symm
    change f (e.symm (out c.start (d a))) = g (e.symm (out c.start (d a)))
    rw [h]
    exact DFunLike.congr_fun hu a
  exact (MonoidHom.cancel_right e.symm.surjective).mp he
end BK.Geo.Grid
