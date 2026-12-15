import BoundaryKernels.Patches

/-! Closing routes on two patches chosen to agree on their intersection. -/
noncomputable section
open scoped unitInterval
open CategoryTheory
namespace BK.Geo.Grid
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U V : Set X} {o : X}

open Classical in
def based [PathConnectedSpace X] (o : X) : Frame o :=
  fun t => if h : o = t then jump h else route (PathConnectedSpace.somePath _ _)

theorem based_at [PathConnectedSpace X] (o : X) : based o o = 𝟙 _ := by
  unfold based
  rw [dif_pos rfl]
  rfl

theorem via (f : C(X,Y)) (τ : Frame o) (σ' : Frame (f o))
    (h : ∀ t, σ' (f t) = travel f (τ t)) (p : C(I,X)) :
    label σ' (f.comp p) = induced f o (label τ p) := by
  change σ' (f (p 0)) ≫ travel f (route (raw p)) ≫ Groupoid.inv (σ' (f (p 1))) =
    travel f (τ (p 0) ≫ route (raw p) ≫ Groupoid.inv (τ (p 1)))
  rw [h,h,travel_trans,travel_trans,travel_inv]

theorem via_at (f : C(X,Y)) (τ : Frame o) (σ' : Frame (f o))
    (h : ∀ t, σ' (f t) = travel f (τ t)) (ht : τ o = 𝟙 _) :
    σ' (f o) = 𝟙 _ := by
  rw [h,ht]
  rfl

def lhs (U V : Set X) : C(↥(U ∩ V),U) :=
  ⟨fun t => ⟨t.val,t.property.1⟩, continuous_subtype_val.subtype_mk _⟩

def rhs (U V : Set X) : C(↥(U ∩ V),V) :=
  ⟨fun t => ⟨t.val,t.property.2⟩, continuous_subtype_val.subtype_mk _⟩

variable (z : ↥(U ∩ V))

open Classical in
def onFirst [PathConnectedSpace U] [PathConnectedSpace (↥(U ∩ V))] :
    Frame (lhs U V z) :=
  fun t => if h : t.val ∈ V then
    travel (lhs U V) (based z ⟨t.val,t.property,h⟩)
  else based (lhs U V z) t

open Classical in
def onSecond [PathConnectedSpace V] [PathConnectedSpace (↥(U ∩ V))] :
    Frame (rhs U V z) :=
  fun t => if h : t.val ∈ U then
    travel (rhs U V) (based z ⟨t.val,h,t.property⟩)
  else based (rhs U V z) t

variable [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↥(U ∩ V))]

omit [PathConnectedSpace V] in
theorem first_seam (t : ↥(U ∩ V)) :
    onFirst z (lhs U V t) = travel (lhs U V) (based z t) := by
  unfold onFirst
  rw [dif_pos (show (lhs U V t).val ∈ V from t.property.2)]
  rfl

omit [PathConnectedSpace U] in
theorem second_seam (t : ↥(U ∩ V)) :
    onSecond z (rhs U V t) = travel (rhs U V) (based z t) := by
  unfold onSecond
  rw [dif_pos (show (rhs U V t).val ∈ U from t.property.1)]
  rfl

omit [PathConnectedSpace V] in
theorem first_unit : onFirst z (lhs U V z) = 𝟙 _ :=
  via_at _ _ _ (first_seam z) (based_at z)

open Classical in
def global (D : OpenPair U V) : Frame z.val := fun t =>
  if h : t ∈ U then travel (inc U) (onFirst z ⟨t,h⟩)
  else travel (inc V) (onSecond z ⟨t,(D.union t).resolve_left h⟩)

variable (D : OpenPair U V)

theorem global_first (u : U) :
    global z D (inc U u) = travel (inc U) (onFirst z u) := by
  unfold global
  rw [dif_pos (show inc U u ∈ U from u.property)]
  rfl

theorem global_second (v : V) :
    global z D (inc V v) = travel (inc V) (onSecond z v) := by
  unfold global
  split_ifs with h
  · let t : ↥(U ∩ V) := ⟨v.val,h,v.property⟩
    change travel (inc U) (onFirst z (lhs U V t)) = travel (inc V) (onSecond z (rhs U V t))
    rw [first_seam,second_seam]
    obtain ⟨p,hp⟩ := represented (based z t)
    rw [← hp]
    rfl
  · rfl

theorem global_unit : global z D z.val = 𝟙 _ :=
  via_at _ _ _ (global_first z D) (first_unit z)

include D in
omit [PathConnectedSpace V] in
/-- A simply connected second patch contributes no generators. -/
theorem onto_of_open [SimplyConnectedSpace V] :
    Function.Surjective (induced (inc U) (lhs U V z)) := by
  intro t
  obtain ⟨p,rfl⟩ := loop_rep t
  let f := induced (inc U) (lhs U V z)
  let τ := global z D
  have aux : label τ (part p.toContinuousMap 0 1) ∈ f.range := by
    apply D.atlas.chain p.toContinuousMap (fun a b => label τ (part p.toContinuousMap a b) ∈ f.range)
    · rw [part_point,label_const]
      exact Subgroup.one_mem _
    intro a b hab hs ih
    rw [← label_split τ _ 0 a b]
    apply Subgroup.mul_mem _ ih
    obtain ⟨i,hi⟩ := hs
    cases i
    · let q := into (U := U) (part p.toContinuousMap a b) (fun s => hi _ (between hab s))
      exact ⟨label (onFirst z) q,(via (inc U) _ _ (global_first z D) q).symm⟩
    · let q := into (U := V) (part p.toContinuousMap a b) (fun s => hi _ (between hab s))
      have he : label τ (part p.toContinuousMap a b) =
          induced (inc V) (rhs U V z) (label (onSecond z) q) :=
        via (o := rhs U V z) (inc V) (onSecond z) τ (global_second z D) q
      have h1 : label (onSecond z) q = 1 :=
        @Subsingleton.elim (Path.Homotopic.Quotient (rhs U V z) (rhs U V z)) _ _ _
      rw [he,h1,map_one]
      exact Subgroup.one_mem _
  rw [part_all,label_loop τ (global_unit z D)] at aux
  exact aux

end BK.Geo.Grid

