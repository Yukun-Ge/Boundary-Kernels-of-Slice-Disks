import BoundaryKernels.MovieCover

/-! The full two-open-set universal property for fundamental groups.
Uniqueness uses subdivision again. This time neither set need be simply connected. -/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
variable {X F : Type} [TopologicalSpace X] [Group F] {U V : Set X}

namespace Descent
variable (r : Rule U F) (s : Rule V F)

def Agree : Prop :=
  ∀ p : C(I,↥(U ∩ V)), r.val ((lhs U V).comp p) = s.val ((rhs U V).comp p)

open Classical in
def read (p : C(I,X)) : F :=
  if h : ∀ t, p t ∈ U then r.val (into p h)
  else if k : ∀ t, p t ∈ V then s.val (into p k) else 1

theorem a (p : C(I,U)) : read r s ((inc U).comp p) = r.val p := by
  unfold read
  erw [dif_pos (fun t => (p t).property)]
  rfl

theorem b (h : Agree r s) (p : C(I,V)) :
    read r s ((inc V).comp p) = s.val p := by
  unfold read
  split_ifs with hp hv
  · let q : C(I,↥(U ∩ V)) :=
      ⟨fun t => ⟨(p t).val,hp t,(p t).property⟩,
        (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
    exact h q
  · rfl
  · exact (hv (fun t => (p t).property)).elim

def join (D : OpenPair U V) (h : Agree r s) : Weight D.atlas F :=
  D.assemble (read r s) (by
    intro i
    cases i
    · exact ⟨r,a r s⟩
    · exact ⟨s,b r s h⟩)

end Descent

abbrev rightSeam (z : ↥(U ∩ V)) := induced (rhs U V) z
abbrev other (z : ↥(U ∩ V)) := induced (inc V) (rhs U V z)

theorem on_overlap (z : ↥(U ∩ V)) (a : Pi1 z) : out z (seam z a) = other z (rightSeam z a) := by
  obtain ⟨p,rfl⟩ := loop_rep a
  rfl

variable [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↥(U ∩ V))]
  (D : OpenPair U V) (z : ↥(U ∩ V))

include D in
theorem gluing (f : Pi1 (lhs U V z) →* F) (g : Pi1 (rhs U V z) →* F)
    (comm : ∀ t, f (seam z t) = g (rightSeam z t)) :
    ∃ q : Pi1 z.val →* F, q.comp (out z) = f ∧ q.comp (other z) = g := by
  let r := readFrame (onFirst z) f
  let s := readFrame (onSecond z) g
  have h : Descent.Agree r s := by
    intro p
    change f (label (onFirst z) ((lhs U V).comp p)) = g (label (onSecond z) ((rhs U V).comp p))
    rw [via _ _ _ (first_seam z),via _ _ _ (second_seam z)]
    exact comm _
  let w := Descent.join r s D h
  refine ⟨w.hol _,?_,?_⟩
  · apply MonoidHom.ext
    intro a
    obtain ⟨p,rfl⟩ := loop_rep a
    change w.total ((inc U).comp p.toContinuousMap) = f (loop p)
    rw [w.one_patch _ ⟨false,fun t => (p t).property⟩]
    exact (Descent.a r s p.toContinuousMap).trans (congrArg f (label_loop _ (first_unit z) p))
  · apply MonoidHom.ext
    intro a
    obtain ⟨p,rfl⟩ := loop_rep a
    change w.total ((inc V).comp p.toContinuousMap) = g (loop p)
    rw [w.one_patch _ ⟨true,fun t => (p t).property⟩]
    have u := via_at (rhs U V) (based z) (onSecond z) (second_seam z) (based_at z)
    exact (Descent.b r s h p.toContinuousMap).trans (congrArg g (label_loop _ u p))

include D in
theorem unique_gluing (f g : Pi1 z.val →* F) (a : f.comp (out z) = g.comp (out z))
    (b : f.comp (other z) = g.comp (other z)) : f = g := by
  apply MonoidHom.ext
  intro t
  obtain ⟨p,rfl⟩ := loop_rep t
  let τ := global z D
  have h : f (label τ (part p.toContinuousMap 0 1)) = g (label τ (part p.toContinuousMap 0 1)) := by
    apply D.atlas.chain p.toContinuousMap
      (fun s t => f (label τ (part p.toContinuousMap s t)) = g (label τ (part p.toContinuousMap s t)))
    · rw [part_point,label_const,map_one,map_one]
    intro l r hl hs ih
    rw [← label_split _ _ 0 l r,map_mul,map_mul,ih]
    apply congrArg
    obtain ⟨i,hi⟩ := hs
    cases i
    · let q := into (U := U) (part p.toContinuousMap l r) (fun u => hi _ (between hl u))
      have e : label τ (part p.toContinuousMap l r) = out z (label (onFirst z) q) :=
        via (inc U) (onFirst z) τ (global_first z D) q
      rw [e]
      exact DFunLike.congr_fun a _
    · let q := into (U := V) (part p.toContinuousMap l r) (fun u => hi _ (between hl u))
      have e : label τ (part p.toContinuousMap l r) = other z (label (onSecond z) q) :=
        via (inc V) (onSecond z) τ (global_second z D) q
      rw [e]
      exact DFunLike.congr_fun b _
  rwa [part_all,label_loop τ (global_unit z D)] at h

/-- The canonical map FROM the group pushout TO the space group. -/
def realization (z : ↥(U ∩ V)) :
    Push.Amalg (seam z) (rightSeam z) →* Pi1 z.val :=
  Push.descend _ _ (out z) (other z) (on_overlap z)

include D in
theorem svk : Function.Bijective (realization z) := by
  obtain ⟨g,hg,hg'⟩ := gluing D z (Push.left (seam z) (rightSeam z))
    (Push.right _ _) (Push.glue _ _)
  have h : g.comp (realization z) = MonoidHom.id _ := Push.unique _ _ hg hg'
  have e : (realization z).comp g = MonoidHom.id _ := by
    apply unique_gluing D z
    · rw [MonoidHom.comp_assoc,hg]
      rfl
    · rw [MonoidHom.comp_assoc,hg']
      rfl
  exact ⟨Function.LeftInverse.injective (g := g) (fun a => DFunLike.congr_fun h a),
    fun a => ⟨g a,DFunLike.congr_fun e a⟩⟩

def pushout (D : OpenPair U V) (z : ↥(U ∩ V)) :
    Push.Amalg (seam z) (rightSeam z) ≃* Pi1 z.val :=
  MulEquiv.ofBijective _ (svk D z)

end BK.Geo.Grid

