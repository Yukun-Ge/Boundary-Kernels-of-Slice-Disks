import BoundaryKernels.FillSlit
/-! The two feet of the rectangular disk, and the free generator.
All sets are subsets of the actual three-dimensional complement. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

def U (O : Set E) : Set (space O) := {x | Clear x.val}
def V (O : Set E) : Set (space O) := {x | In x.val}
abbrev Meet (O : Set E) := ↥(U O ∩ V O)
variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

lemma atlas : OpenPair (U O) (V O) :=
  ⟨clear_open.preimage continuous_subtype_val,panel_open.preimage continuous_subtype_val,
    fun x => x.property.2⟩

def before (O : Set E) : ↥(U O) ≃ₜ slit O where
  toFun x := ⟨⟨x.val.val,x.val.property.1⟩,x.property⟩
  invFun y := ⟨⟨y.val.val,y.val.property,Or.inl y.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def forget (O : Set E) := (inc (slit O)).comp (before O : C(↥(U O),slit O))

include h in
theorem unchanged [PathConnectedSpace O] (x : U O) : Function.Bijective (induced (forget O) x) := by
  have eq : induced (forget O) x =
      (induced (inc (slit O)) (before O x)).comp (induced (before O : C(↥(U O),slit O)) x) :=
    MonoidHom.ext (induced_comp _ _ _)
  rw [eq]
  exact (restored h _).comp (homeo_bij _ _)

def window (h : Old O) : ↥(V O) ≃ₜ panel where
  toFun x := ⟨x.val.val,x.property⟩
  invFun v := ⟨⟨v.val,h.empty _ (in_side v.property),Or.inr v.property⟩,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include h in
theorem pc [PathConnectedSpace O] : PathConnectedSpace (U O) := by
  letI := path_slit h
  exact (before O).symm.surjective.pathConnectedSpace (before O).symm.continuous
include h in
theorem sc : SimplyConnectedSpace (V O) := simple_equiv (window h)

def put (h : Old O) (p : E) (i : In p) (e : p.1.2 ≠ 0) : Meet O :=
  ⟨⟨p,h.empty _ (in_side i),Or.inl (Or.inl e)⟩,Or.inl e,i⟩

lemma yne (p : Meet O) : p.val.val.1.2 ≠ 0 := p.property.1.resolve_right (outside p.property.2)
def up (p : Meet O) := decide (0 < p.val.val.1.2)
lemma cup : Continuous (up (O:=O)) := by
  rw [continuous_bool_rng true]
  have a : up ⁻¹' {true} = {p : Meet O | 0 < p.val.val.1.2} := by ext; simp [up]
  have b : (up ⁻¹' {true})ᶜ = {p : Meet O | p.val.val.1.2 < 0} := by
    ext p
    rw [a]
    change (¬0 < p.val.val.1.2) ↔ p.val.val.1.2 < 0
    exact ⟨fun e => lt_of_le_of_ne (le_of_not_gt e) (yne _),fun e => not_lt.mpr (le_of_lt e)⟩
  have c : Continuous (fun p : Meet O => p.val.val.1.2) := by fun_prop
  exact ⟨isOpen_compl_iff.mp (by rw [b];exact isOpen_lt c continuous_const),
    by rw [a];exact isOpen_lt continuous_const c⟩

def endP (d : ℝ) (i : Bool) : E := ((1+d,if i then d else -d),0)
include j in
lemma ep (i : Bool) : In (endP d i) := by
  unfold In endP;dsimp;constructor
  · linarith [j.pos]
  · exact ⟨by linarith [j.small],by norm_num,by norm_num⟩
include j in
lemma ey (i : Bool) : (endP d i).1.2 ≠ 0 := by cases i <;> simp [endP,j.pos.ne']

def root (h : Old O) (j : Fusion.Gap (space O) d) (i : Bool) :=
  put h (endP d i) (ep j i) (ey j i)

include h j in
lemma keep (p : Meet O) (t : I) :
    (segment (root h j (up p)).val.val p.val.val t).1.2 ≠ 0 := by
  change lerp t (if up p then d else -d) p.val.val.1.2 ≠ 0
  rcases lt_or_gt_of_ne (yne p) with q|q
  · have u : up p = false := by simp [up,not_lt.mpr q.le]
    rw [u];exact (neg (neg_lt_zero.mpr j.pos) q t).ne
  · have u : up p = true := by simp [up,q]
    rw [u];exact (pos j.pos q t).ne'

lemma seg_eq (x : E) (t : I) : segment x x t = x := by
  ext <;> simp [segment,lerp] <;> ring

def feet : Feet (Meet O) where
  root := root h j
  side := ⟨up,cup⟩
  mark i := by
    change up (root h j i) = i
    cases i <;> simp [up,root,put,endP,j.pos,not_lt.mpr (neg_nonpos.mpr j.pos.le)]
  sweep := ⟨fun u => put h _ (panelLine (root h j (up u.2)).property.2 u.2.property.2 u.1)
    (keep h j u.2 u.1),by
      have c : Continuous (fun u : I × Meet O => (root h j (up u.2)).val.val) :=
        (continuous_of_discreteTopology (f:=fun i => (root h j i).val.val)).comp (cup.comp continuous_snd)
      unfold put
      apply Continuous.subtype_mk; apply Continuous.subtype_mk
      have q : Continuous (fun x : I × Meet O => x.2.val.val) := by fun_prop
      exact ((lc.comp (continuous_fst.prodMk (c.fst.fst.prodMk q.fst.fst))).prodMk
        (lc.comp (continuous_fst.prodMk (c.fst.snd.prodMk q.fst.snd)))).prodMk
          (lc.comp (continuous_fst.prodMk (c.snd.prodMk q.snd)))⟩
  start p := Subtype.ext (Subtype.ext (segment0 _ _))
  finish p := Subtype.ext (Subtype.ext (segment1 _ _))
  fixed t i := by
    have hu : up (root h j i) = i := by
      cases i <;> simp [up,root,put,endP,j.pos,not_lt.mpr (neg_nonpos.mpr j.pos.le)]
    apply Subtype.ext; apply Subtype.ext
    change segment (root h j (up (root h j i))).val.val (root h j i).val.val t = (root h j i).val.val
    rw [hu,seg_eq]
end BK.Geo.Split
