import BoundaryKernels.Region

/-! Filling the slit restores the original open complement and does not
change the fundamental group. No assumption on the old group. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O)
def slit (O : Set E) : Set O := {p | Clear p.val}
def free (O : Set E) : Set O := {p | Side p.val}

def sideHomeo (h : Old O) : ↥(free O) ≃ₜ side where
  toFun x := ⟨x.val.val,x.property⟩
  invFun y := ⟨⟨y.val,h.empty _ y.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def meetHomeo (h : Old O) : ↥(slit O ∩ free O) ≃ₜ region where
  toFun x := ⟨x.val.val,x.property.2,x.property.1⟩
  invFun y := ⟨⟨y.val,h.empty _ y.property.1⟩,y.property.2,y.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma restore : OpenPair (slit O) (free O) := by
  refine ⟨clear_open.preimage continuous_subtype_val,side_open.preimage continuous_subtype_val,?_⟩
  intro x
  by_cases h : Side x.val
  · exact Or.inr h
  · unfold Side at h
    exact Or.inl (Or.inr (Or.inl (by linarith)))

def trim (h : Old O) (c : ℝ) (hc : 1/2 < c) (hc' : c < 1) : C(↥O,slit O) :=
  let f (v : O) : E := ((min v.val.1.1 c,v.val.1.2),v.val.2)
  have ok (v : O) : f v ∈ O := by
    by_cases e : v.val.1.1 ≤ c
    · simp [f,min_eq_left e]
    · exact h.empty _ (show 1/2 < min v.val.1.1 c from lt_min (hc.trans (not_le.mp e)) hc)
  ⟨fun v => ⟨⟨f v,ok v⟩,Or.inr (Or.inl ((min_le_right _ c).trans_lt hc'))⟩,
    by unfold f;fun_prop⟩

def joinPt (h : Old O) : ↥(slit O ∩ free O) := (meetHomeo h).symm
  ⟨((3/4,0),0),by norm_num [region,Side,Clear,Out]⟩

include h in
theorem path_slit [PathConnectedSpace O] : PathConnectedSpace (slit O) := by
  have reach (y : slit O) : Joined (lhs _ _ (joinPt h)) y := by
    by_cases a : Side y.val.val
    · letI : PathConnectedSpace (↥(slit O ∩ free O)) :=
        (meetHomeo h).symm.surjective.pathConnectedSpace (meetHomeo h).symm.continuous
      exact ⟨(PathConnectedSpace.somePath (joinPt h) (⟨y.val,y.property,a⟩ : ↥(slit O ∩ free O))).map
        (lhs _ _).continuous⟩
    · let f := trim h (3/4) (by norm_num) (by norm_num)
      have e : f y.val = y := by
        apply Subtype.ext
        apply Subtype.ext
        unfold Side at a
        exact Prod.ext (Prod.ext (min_eq_left (by linarith)) rfl) rfl
      have g : f (joinPt h).val = lhs _ _ (joinPt h) :=
        Subtype.ext (Subtype.ext (Prod.ext (Prod.ext (min_self _) rfl) rfl))
      exact ⟨((PathConnectedSpace.somePath (joinPt h).val y.val).map f.continuous).cast g.symm e.symm⟩
  exact ⟨⟨lhs _ _ (joinPt h)⟩,fun x y => (reach x).symm.trans (reach y)⟩

theorem simple_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (e : X ≃ₜ Y) : SimplyConnectedSpace X := by
  let t : ContinuousMap.HomotopyEquiv (TopCat.of X) (TopCat.of Y) := e.toHomotopyEquiv
  exact ⟨⟨(FundamentalGroupoidFunctor.equivOfHomotopyEquiv t).trans
    (SimplyConnectedSpace.equiv_unit (X:=Y)).some⟩⟩

include h in
theorem restored [PathConnectedSpace O] (x : slit O) :
    Function.Bijective (induced (inc (slit O)) x) := by
  letI := path_slit h
  letI := (sideHomeo h).contractibleSpace
  letI := simple_equiv (meetHomeo h)
  let z := joinPt h
  have b : Function.Bijective (out z) := by
    refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_,(vanKampen restore z).1⟩
    apply le_bot_iff.mp
    apply kernel_le restore z
    intro w
    haveI : Subsingleton (Pi1 z) :=
      inferInstanceAs (Subsingleton (Path.Homotopic.Quotient z z))
    rw [Subsingleton.elim w 1,map_one]
    exact Subgroup.one_mem _
  let u := inc (slit O)
  let p := based x (lhs _ _ z)
  refine ⟨?_,move_surj _ p b.2⟩
  intro s t e
  apply (along p).symm.injective
  apply b.1
  apply (along (travel u p)).injective
  change along _ (induced u _ _) = along _ (induced u _ _)
  rw [←along_map,←along_map,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact e
end BK.Geo.Split
