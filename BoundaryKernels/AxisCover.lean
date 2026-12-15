import BoundaryKernels.UnslitWord

/-! A two-slit computation in three-space minus an axis, normalized
at the vertices of the actual triangular meridian of size d. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
namespace Axis

def cut (e : ℝ) : Set axisFree := {p | p.val.1.2 ≠ 0 ∨ 0 < e*p.val.1.1}

lemma opened (e : ℝ) : IsOpen (cut e) :=
  (isOpen_ne_fun continuous_subtype_val.fst.snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst.fst))

lemma cover : OpenPair (cut 1) (cut (-1)) := by
  refine ⟨opened _,opened _,fun p => ?_⟩
  rcases p.property with hx|hy
  · rcases lt_or_gt_of_ne hx with h|h
    · exact .inr (.inr (by linarith))
    · exact .inl (.inr (by linarith))
  exact .inl (.inl hy)

def slitEquiv (e : ℝ) : ↥(cut e) ≃ₜ Normal.slit 1 e where
  toFun x := ⟨⟨(x.val.val.1,fun _ => x.val.val.2),x.val.property⟩,x.property⟩
  invFun y := ⟨⟨(y.val.val.1,y.val.val.2 0),y.val.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext;apply Subtype.ext;apply Prod.ext
    · rfl
    funext i
    exact congrArg y.val.val.2 (Subsingleton.elim _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma simple (e : ℝ) (he : e ≠ 0) : SimplyConnectedSpace (cut e) := by
  letI := Normal.shrink 1 e he
  exact simple_equiv (slitEquiv e)

abbrev Both := ↥(cut 1 ∩ cut (-1))
def put (p : E) (e : p.1.2 ≠ 0) : Both := ⟨⟨p,Or.inr e⟩,Or.inl e,Or.inl e⟩
lemma yn (p : Both) : p.val.val.1.2 ≠ 0 := by
  intro h
  have l := p.property.1.resolve_left (not_ne_iff.mpr h)
  have r := p.property.2.resolve_left (not_ne_iff.mpr h)
  linarith

def side (p : Both) := decide (0 < p.val.val.1.2)
lemma cs : Continuous side := by
  rw [continuous_bool_rng true]
  have a : side ⁻¹' {true} = {p : Both | 0 < p.val.val.1.2} := by ext; simp [side]
  have b : (side ⁻¹' {true})ᶜ = {p : Both | p.val.val.1.2 < 0} := by
    ext p
    rw [a]
    change (¬0 < p.val.val.1.2) ↔ p.val.val.1.2 < 0
    exact ⟨fun e => lt_of_le_of_ne (le_of_not_gt e) (yn _),fun e => not_lt.mpr (le_of_lt e)⟩
  have c : Continuous (fun p : Both => p.val.val.1.2) := by fun_prop
  exact ⟨isOpen_compl_iff.mp (by rw [b];exact isOpen_lt c continuous_const),
    by rw [a];exact isOpen_lt continuous_const c⟩

variable {d : ℝ} (hd : 0 < d)
def root (i : Bool) := put (vertex d false i) (by cases i <;> simp [vertex,hd.ne'])

lemma tag (i : Bool) : side (root hd i) = i := by
  cases i <;> simp [side,root,put,vertex,hd,not_lt.mpr (neg_nonpos.mpr hd.le)]

lemma keep (p : Both) (t : I) :
    (segment (root hd (side p)).val.val p.val.val t).1.2 ≠ 0 := by
  change lerp t (if side p then d else -d) p.val.val.1.2 ≠ 0
  rcases lt_or_gt_of_ne (yn p) with q|q
  · have u : side p = false := by simp [side,not_lt.mpr q.le]
    rw [u];exact (neg (neg_lt_zero.mpr hd) q t).ne
  · have u : side p = true := by simp [side,q]
    rw [u];exact (pos hd q t).ne'

def feet : Feet Both where
  root := root hd
  side := ⟨side,cs⟩
  mark := tag hd
  sweep := ⟨fun u => put _ (keep hd u.2 u.1),by
      have c : Continuous (fun u : I × Both => (root hd (side u.2)).val.val) :=
        (continuous_of_discreteTopology (f:=fun i => (root hd i).val.val)).comp (cs.comp continuous_snd)
      unfold put
      apply Continuous.subtype_mk; apply Continuous.subtype_mk
      have q : Continuous (fun x : I × Both => x.2.val.val) := by fun_prop
      exact ((lc.comp (continuous_fst.prodMk (c.fst.fst.prodMk q.fst.fst))).prodMk
        (lc.comp (continuous_fst.prodMk (c.fst.snd.prodMk q.fst.snd)))).prodMk
          (lc.comp (continuous_fst.prodMk (c.snd.prodMk q.snd)))⟩
  start p := Subtype.ext (Subtype.ext (segment0 _ _))
  finish p := Subtype.ext (Subtype.ext (segment1 _ _))
  fixed t i := by
    apply Subtype.ext; apply Subtype.ext
    change segment (root hd (side (root hd i))).val.val (root hd i).val.val t = (root hd i).val.val
    rw [tag,seg_eq]
end Axis
end BK.Geo.Split.Ends
