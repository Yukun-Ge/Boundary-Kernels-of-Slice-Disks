import BoundaryKernels.Box

/-! The right half-space minus the closed spanning rectangle is simply
connected. It is not necessary to contract the complement of this disk. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

def patch (e : ℝ) : Set region := {v | 0 < e * v.val.1.2 ∨ Out v.val}
lemma opened (e : ℝ) : IsOpen (patch e) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst.snd)).union
    (outside_open.preimage continuous_subtype_val)

theorem cover : OpenPair (patch 1) (patch (-1)) := by
  refine ⟨opened _,opened _,fun p => ?_⟩
  rcases p.property.2 with h|h
  · rcases lt_or_gt_of_ne h with a|a
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (Or.inl (by linarith))
  exact Or.inl (Or.inr h)

def pin (e : ℝ) (x z : ℝ) (hx : 1/2 < x) (he : e ≠ 0) : patch e :=
  ⟨⟨((x,e),z),hx,Or.inl he⟩,Or.inl (mul_self_pos.mpr he)⟩

def mark {e : ℝ} (p : patch e) (t : I) : E :=
  ((p.val.val.1.1,lerp t e p.val.val.1.2),p.val.val.2)

theorem clearPos {e y : ℝ} (h : 0 < e*y) : y ≠ 0 := fun h0 => by rw [h0,mul_zero] at h;exact lt_irrefl _ h

theorem marked {e : ℝ} (he : e ≠ 0) (p : patch e) (t : I) :
    0 < e * (mark p t).1.2 ∨ Out (mark p t) := by
  rcases p.property with a|a
  · left
    change 0 < e * lerp t e p.val.val.1.2
    have H := pos (mul_self_pos.mpr he) a t
    unfold lerp at H ⊢
    linarith
  exact Or.inr a

theorem shrink_patch (e : ℝ) (he : e ≠ 0) : ContractibleSpace (patch e) := by
  let f : C(↥(patch e),↥(patch e)) :=
    ⟨fun p => pin e _ p.val.val.2 p.val.property.1 he,by unfold pin; fun_prop⟩
  let c := pin e 2 0 (by norm_num) he
  have H : ContinuousMap.Homotopy (ContinuousMap.const _ c) f :=
    { toFun := fun u => pin e (lerp u.1 2 u.2.val.val.1.1) (lerp u.1 0 u.2.val.val.2)
        (pos (by norm_num) u.2.val.property.1 u.1) he
      continuous_toFun := by unfold pin lerp; fun_prop
      map_zero_left := by intro p; apply Subtype.ext;apply Subtype.ext;simp [pin,c]
      map_one_left := by intro p;apply Subtype.ext;apply Subtype.ext;simp [pin,f] }
  have J : ContinuousMap.Homotopy f (ContinuousMap.id (patch e)) :=
    { toFun := fun u => ⟨⟨mark u.2 u.1,u.2.val.property.1,
        (marked he u.2 u.1).imp_left clearPos⟩,marked he u.2 u.1⟩
      continuous_toFun := by unfold mark lerp; fun_prop
      map_zero_left := by intro p;apply Subtype.ext;apply Subtype.ext;simp [mark,f,pin]
      map_one_left := by intro p;apply Subtype.ext;apply Subtype.ext;simp [mark] }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨(H.trans J).symm⟩⟩

abbrev T := ↥(patch 1 ∩ patch (-1))
def pt (p : E) (h : Side p) (o : Out p) : T :=
  ⟨⟨p,h,Or.inr o⟩,Or.inr o,Or.inr o⟩
def centre := pt ((3/4,0),2) (by norm_num [Side]) (by norm_num [Out])
lemma proj (x : T) : Out x.val.val := by
  rcases x.property.1 with h|h
  · rcases x.property.2 with g|g
    · linarith
    · exact g
  exact h

theorem horizontal (x y : T) (h : ∀ t, Out (segment x.val.val y.val.val t)) : Joined x y := by
  refine ⟨⟨⟨fun t => pt (segment x.val.val y.val.val t) (pos x.val.property.1 y.val.property.1 t) (h t),?_⟩,
    Subtype.ext (Subtype.ext (segment0 _ _)),Subtype.ext (Subtype.ext (segment1 _ _))⟩⟩
  unfold pt segment lerp
  fun_prop

theorem reach (x : T) : Joined x centre := by
  let c := x.val.val.1.1
  let z := x.val.val.2
  have d : 1/2 < c := x.val.property.1
  have r : (1:ℝ)/2 < 3/4 := by norm_num
  have m : (3:ℝ)/4 < 1 := by norm_num
  have v : (1:ℝ) < 2 := by norm_num
  let y := pt ((c,0),2) d (Or.inr (Or.inr (Or.inr v)))
  let w := pt ((3/4,0),z) r (Or.inl m)
  have Y : Joined y centre := horizontal y centre (fun t => Or.inr (Or.inr (Or.inr (pos v v t))))
  have W : Joined w centre := horizontal w centre (fun t => Or.inl (neg m m t))
  rcases proj x with h|h|h|h
  · exact (horizontal x y fun t => Or.inl (neg h h t)).trans Y
  · exact (horizontal x y fun t => Or.inr (Or.inl (pos h h t))).trans Y
  · exact (horizontal x w fun t => Or.inr (Or.inr (Or.inl (neg h h t)))).trans W
  · exact (horizontal x w fun t => Or.inr (Or.inr (Or.inr (pos h h t)))).trans W

instance region_sc : SimplyConnectedSpace region := by
  letI := shrink_patch 1 one_ne_zero
  letI := shrink_patch (-1) (by norm_num)
  letI : PathConnectedSpace T := ⟨⟨centre⟩,fun x y => (reach x).trans (reach y).symm⟩
  letI := connected_join cover centre
  have h : ∀ t : Pi1 centre.val, t = 1 := by
    intro t
    obtain ⟨w,rfl⟩ := (vanKampen cover centre).1 t
    rw [show w = 1 from by
      haveI : Subsingleton (Pi1 (lhs _ _ centre)) := inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (lhs _ _ centre) (lhs _ _ centre)))
      exact Subsingleton.elim _ _,map_one]
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance,?_⟩
  intro x y p q
  have e := h (close (based centre.val) (route p ≫ CategoryTheory.Groupoid.inv (route q)))
  have a : (route p) ≫ CategoryTheory.Groupoid.inv (route q) = 𝟙 _ :=
    (along (based centre.val x)).injective (e.trans (map_one _).symm)
  have b : route p = route q := by
    calc
      _ = (route p ≫ Groupoid.inv (route q)) ≫ route q := by simp
      _ = _ := by rw [a,Category.id_comp]
  exact @Quotient.exact _ (Path.Homotopic.setoid x y) p q b
end BK.Geo.Split
