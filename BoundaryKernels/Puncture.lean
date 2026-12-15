import BoundaryKernels.BandRim
import BoundaryKernels.Switch

/-! Cutting out a strip preserves path connectedness. Filling it kills
exactly the class of the meridian of that strip. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cuff
open Grid Arc Split

variable {X : Type} [TopologicalSpace X] {D V : Set X}

theorem connected_left [PathConnectedSpace X] [PathConnectedSpace (↥(D ∩ V))]
    (h : OpenPair D V) (z : ↥(D ∩ V)) : PathConnectedSpace D := by
  have reach (x : D) : Joined (lhs D V z) x := by
    let p := PathConnectedSpace.somePath z.val x.val
    let R := fun (_ t : I) => ∀ a : p t ∈ D, Joined (lhs D V z) (⟨p t,a⟩ : D)
    have u : R 0 0 := by
      intro a
      have e : (⟨p 0,a⟩ : D) = lhs D V z := Subtype.ext p.source
      rw [e]
    have all : R 0 1 := by
      apply h.atlas.chain p.toContinuousMap R u
      rintro a b hab ⟨i,hi⟩ ha hb
      cases i with
      | false =>
        have v (t : I) : p (line a b t) ∈ D := hi _ (between hab t)
        have w : p a ∈ D := hi _ (left_mem_Icc.mpr hab)
        refine (ha w).trans ⟨⟨into (part p.toContinuousMap a b) v,?_,?_⟩⟩
        · exact Subtype.ext (congrArg p (at0 _ _))
        · exact Subtype.ext (congrArg p (at1 _ _))
      | true =>
        have e : p b ∈ V := hi _ (right_mem_Icc.mpr hab)
        exact ⟨(PathConnectedSpace.somePath z (⟨p b,hb,e⟩ : ↥(D ∩ V))).map (lhs _ _).continuous⟩
    have k : p 1 ∈ D := p.target.symm ▸ x.property
    have e : (⟨p 1,k⟩ : D) = x := Subtype.ext p.target
    rw [←e]
    exact all k
  exact ⟨⟨lhs D V z⟩,fun a b => (reach a).symm.trans (reach b)⟩

structure Patch (D : Set X) where
  V : Set X
  op : OpenPair D V
  chart : ↥V ≃ₜ slab
  meet : ↥(D ∩ V) ≃ₜ rim

namespace Patch
variable (c : Patch D)
abbrev z := c.meet.symm start
abbrev atZ := lhs _ _ c.z
abbrev loopAt := seam c.z (induced (c.meet.symm : C(↥rim,↥(D ∩ c.V))) start around)

theorem meets : PathConnectedSpace (↥(D ∩ c.V)) :=
  c.meet.symm.surjective.pathConnectedSpace c.meet.symm.continuous
include c in
theorem toLeft [PathConnectedSpace X] : PathConnectedSpace D := by
  letI := c.meets
  exact connected_left c.op c.z
include c in
theorem whole [PathConnectedSpace D] : PathConnectedSpace X := by
  letI := c.chart.contractibleSpace
  exact connected_join c.op c.z

theorem filled [PathConnectedSpace D] : Saddle (induced (inc D) c.atZ) c.loopAt := by
  letI := c.meets
  letI := c.chart.contractibleSpace
  apply saddle_of_generator c.op c.z
  intro p
  obtain ⟨u,rfl⟩ := (homeo_bij c.meet.symm start).2 p
  obtain ⟨n,rfl⟩ := cycles u
  exact ⟨n,map_zpow _ _ _⟩

include c in
theorem onto [PathConnectedSpace D] (x : D) : Function.Surjective (induced (inc D) x) :=
  move_surj _ (based x c.atZ) c.filled.1

end Patch
end BK.Geo.Cuff
