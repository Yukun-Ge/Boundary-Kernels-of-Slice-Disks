import BoundaryKernels.SquareCover

/-!
An unconditional local model in dimension n+2.
For n = 2 this is the complement of the flat codimension-two plane
in real four-space. We use the two slit charts and a diamond-shaped
meridian with explicit vertices. Its winding is normalized to +1.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid.Normal
variable (n : ℕ)

abbrev Space := (ℝ × ℝ) × (Fin n → ℝ)
def deleted : Set (Space n) := {x | x.1.1 ≠ 0 ∨ x.1.2 ≠ 0}
abbrev Outside := ↥(deleted n)

def slit (e : ℝ) : Set (Outside n) :=
  {x | x.val.1.2 ≠ 0 ∨ 0 < e * x.val.1.1}

theorem opened (e : ℝ) : IsOpen (slit n e) := by
  exact (isOpen_ne_fun continuous_subtype_val.fst.snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst.fst))

theorem cover : OpenPair (slit n 1) (slit n (-1)) := by
  refine ⟨opened _ _,opened _ _,?_⟩
  intro x
  rcases x.property with h|h
  · rcases lt_or_gt_of_ne h with l|r
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (Or.inr (by linarith))
  · exact Or.inl (Or.inl h)

def mix (u : I) (a b : Space n) : Space n :=
  (1 - (u : ℝ)) • a + (u : ℝ) • b

@[simp] theorem mix0 (a b : Space n) : mix n 0 a b = a := by simp [mix]
@[simp] theorem mix1 (a b : Space n) : mix n 1 a b = b := by simp [mix]
@[simp] theorem mix_same (s : I) (a : Space n) : mix n s a a = a := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]

def anchor (e : ℝ) : Space n := ((e,0),0)

theorem keep (e : ℝ) (he : e ≠ 0) (u : I) (p : slit n e) :
    (mix n u (anchor n e) p.val.val).1.2 ≠ 0 ∨
    0 < e * (mix n u (anchor n e) p.val.val).1.1 := by
  by_cases h : (u : ℝ) = 0
  · rw [show u = 0 from Subtype.ext h,mix0]
    exact Or.inr (mul_self_pos.mpr he)
  rcases p.property with hy|hx
  · left
    change (1 - (u : ℝ)) * 0 + (u : ℝ) * p.val.val.1.2 ≠ 0
    rw [mul_zero,zero_add]
    exact mul_ne_zero h hy
  · right
    change 0 < e * ((1 - (u : ℝ)) * e + (u : ℝ) * p.val.val.1.1)
    rw [show e * ((1 - (u : ℝ)) * e + (u : ℝ) * p.val.val.1.1) =
      (1 - (u : ℝ)) * (e * e) + (u : ℝ) * (e * p.val.val.1.1) by ring]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr u.2.2) (mul_self_nonneg _))
      (mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm h)) hx)

theorem outside_of_slit {e : ℝ} {x : Space n} (h : x.1.2 ≠ 0 ∨ 0 < e * x.1.1) :
    x ∈ deleted n := by
  rcases h with h|h
  · exact Or.inr h
  · refine Or.inl (fun he => ?_)
    rw [he,mul_zero] at h
    exact (lt_irrefl _ h)

def centre (e : ℝ) (he : e ≠ 0) : slit n e :=
  ⟨⟨anchor n e,Or.inl he⟩,Or.inr (mul_self_pos.mpr he)⟩

def spread (e : ℝ) (he : e ≠ 0) : C(I × (slit n e),slit n e) :=
  ⟨fun p => ⟨⟨mix n p.1 (anchor n e) p.2.val.val,
    outside_of_slit n (keep n e he p.1 p.2)⟩,keep n e he p.1 p.2⟩,
    by apply Continuous.subtype_mk; apply Continuous.subtype_mk; unfold mix; fun_prop⟩

theorem shrink (e : ℝ) (he : e ≠ 0) : ContractibleSpace (slit n e) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have H : ContinuousMap.Homotopy (ContinuousMap.const _ (centre n e he))
      (ContinuousMap.id (slit n e)) :=
    { toContinuousMap := spread n e he
      map_zero_left := fun p => Subtype.ext (Subtype.ext (mix0 n _ _))
      map_one_left := fun p => Subtype.ext (Subtype.ext (mix1 n _ _)) }
  exact ⟨_,⟨H.symm⟩⟩

abbrev Overlap := ↥(slit n 1 ∩ slit n (-1))

theorem vertical (p : Overlap n) : p.val.val.1.2 ≠ 0 := by
  rcases p.property.1 with h|h
  · exact h
  rcases p.property.2 with k|k
  · exact k
  linarith

def up (p : Overlap n) : Bool := decide (0 < p.val.val.1.2)

theorem up_continuous : Continuous (up n) := by
  rw [continuous_bool_rng true]
  have h : up n ⁻¹' {true} = {p : Overlap n | 0 < p.val.val.1.2} := by
    ext p
    simp [up]
  have k : (up n ⁻¹' {true})ᶜ = {p : Overlap n | p.val.val.1.2 < 0} := by
    ext p
    rw [h]
    change ¬ 0 < p.val.val.1.2 ↔ p.val.val.1.2 < 0
    exact ⟨fun a => lt_of_le_of_ne (le_of_not_gt a) (vertical n p),fun a => not_lt.mpr a.le⟩
  have u : Continuous (fun p : Overlap n => p.val.val.1.2) := by fun_prop
  exact ⟨isOpen_compl_iff.mp (by rw [k]; exact isOpen_lt u continuous_const),
    by rw [h]; exact isOpen_lt continuous_const u⟩

def mark (i : Bool) : Overlap n :=
  let a : ℝ := if i then 1 else -1
  have ha : a ≠ 0 := by cases i <;> norm_num [a]
  ⟨⟨((0,a),0),Or.inr ha⟩,Or.inl ha,Or.inl ha⟩

theorem keep_side (p : Overlap n) (u : I) :
    (mix n u (mark n (up n p)).val.val p.val.val).1.2 ≠ 0 := by
  change (1 - (u : ℝ)) * (if up n p then (1 : ℝ) else -1) + (u : ℝ) * p.val.val.1.2 ≠ 0
  rcases lt_or_gt_of_ne (vertical n p) with hl|hr
  · rw [if_neg (by simp [up,not_lt.mpr hl.le])]
    by_cases h : (u : ℝ) = 0
    · rw [h]; norm_num
    · exact ne_of_lt (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u.2.2) (by norm_num))
        (mul_neg_of_pos_of_neg (lt_of_le_of_ne u.2.1 (Ne.symm h)) hl))
  · rw [if_pos (by simp [up,hr])]
    by_cases h : (u : ℝ) = 0
    · rw [h]; norm_num
    · exact ne_of_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr u.2.2) zero_le_one)
        (mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm h)) hr))

def pair : Feet (Overlap n) where
  root := mark n
  side := ⟨up n,up_continuous n⟩
  mark i := by cases i <;> norm_num [up,mark]
  sweep := ⟨fun p => ⟨⟨mix n p.1 (mark n (up n p.2)).val.val p.2.val.val,
    Or.inr (keep_side n p.2 p.1)⟩,Or.inl (keep_side n p.2 p.1),Or.inl (keep_side n p.2 p.1)⟩,by
      have h : Continuous (fun p : Overlap n => (mark n (up n p)).val.val) :=
        (continuous_of_discreteTopology (f := fun i => (mark n i).val.val)).comp (up_continuous n)
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      unfold mix
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (h.comp continuous_snd) |>.add ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))⟩
  start p := Subtype.ext (Subtype.ext (mix0 n _ _))
  finish p := Subtype.ext (Subtype.ext (mix1 n _ _))
  fixed s i := by
    have hi : up n (mark n i) = i := by cases i <;> norm_num [up,mark]
    apply Subtype.ext
    apply Subtype.ext
    change mix n s (mark n (up n (mark n i))).val.val (mark n i).val.val = _
    rw [hi,mix_same]

def ray (e : ℝ) (he : e ≠ 0) (p : slit n e) : Path (centre n e he) p where
  toFun s := spread n e he (s,p)
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Subtype.ext (mix0 n _ _))
  target' := Subtype.ext (Subtype.ext (mix1 n _ _))

def diamond : Crossing (slit n 1) (slit n (-1)) where
  feet := pair n
  oldArc := (ray n 1 one_ne_zero _).symm.trans (ray n 1 one_ne_zero _)
  newArc := (ray n (-1) (by norm_num) _).symm.trans (ray n (-1) (by norm_num) _)

def belt : Belt (Outside n) where
  A := slit n 1
  B := slit n (-1)
  cover := cover n
  left := by letI := shrink n 1 one_ne_zero; infer_instance
  right := by letI := shrink n (-1) (by norm_num); infer_instance
  arcs := diamond n

theorem winding : ∃ e : Pi1 (diamond n).start.val ≃* Multiplicative ℤ,
    e (diamond n).generator = Multiplicative.ofAdd (1 : ℤ) :=
  (belt n).integer

end BK.Geo.Grid.Normal


namespace BK.Geo.Grid
namespace Normal
theorem four : ∃ e : Pi1 (diamond 2).start.val ≃* Multiplicative ℤ,
    e (diamond 2).generator = Multiplicative.ofAdd (1 : ℤ) :=
  winding 2

/-- Only a continuous map and a free homotopy are required.
The target is commutative so a change of basepoint cannot affect the answer. -/
theorem read {n : ℕ} {X : Type} [TopologicalSpace X] {x : X} (p : Path x x)
    (f : C(X,Outside n)) (h : Annular (p.map f.continuous) (diamond n).circuit) :
    ∃ w : Pi1 x →* Multiplicative ℤ, w (loop p) = Multiplicative.ofAdd (1 : ℤ) := by
  letI := (belt n).connected
  let τ := based (f x)
  obtain ⟨a,ha⟩ := conjugate h τ
  rw [label_loop τ (based_at _) _,label_path] at ha
  let d := along (τ (diamond n).start.val)
  change induced f x (loop p) * a = a * d (diamond n).generator at ha
  obtain ⟨e,he⟩ := winding n
  let E := d.symm.trans e
  have hr := congrArg E ha
  rw [map_mul,map_mul,mul_comm (E a)] at hr
  have he' : E (d (diamond n).generator) = Multiplicative.ofAdd (1 : ℤ) := by
    change e (d.symm (d _)) = _
    rw [d.symm_apply_apply,he]
  exact ⟨E.toMonoidHom.comp (induced f x),(mul_right_cancel hr).trans he'⟩
end Normal

/-- A geometric sufficient condition for the local replacement input. -/
theorem Insertion.of_normal {n : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (s : Step Y X) (c : PathConnectedSpace s.V) (b : Belt (↥(s.U ∩ s.V)))
    (f : C(s.V,Normal.Outside n))
    (h : Annular ((b.arcs.circuit.map (rhs s.U s.V).continuous).map f.continuous)
      (Normal.diamond n).circuit) :
    ∃ p : Insertion Y X, p.step = s := by
  obtain ⟨w,hw⟩ := Normal.read _ f h
  exact ⟨⟨s,c,b,w,hw⟩,rfl⟩

end BK.Geo.Grid
