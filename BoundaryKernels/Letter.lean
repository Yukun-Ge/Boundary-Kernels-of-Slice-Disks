import BoundaryKernels.Evaluation

/-! Translation from an element of the free group to an actual finite band
word. All occurrences of the new variable refer to the first positive shift. -/
noncomputable section
namespace BK.Prescribe
open Function Subgroup
variable {G F C : Type} [Group G] [Group F]

def raw (c : C → F) (y : F) : FreeGroup (Option C) →* F :=
  FreeGroup.lift (fun t => match t with
    | none => y
    | some a => c a)

def spells (w : Word C) (u : FreeGroup (Option C)) : Prop :=
  ∀ (K : Type) [Group K] (c : C → K) (z : ℕ → K), w.eval c z = raw c (z 0) u

theorem spelling (u : FreeGroup (Option C)) : ∃ w, spells w u := by
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨.one,fun _ _ _ _ => (map_one _).symm⟩
  | Cp i =>
    cases i with
    | none => exact ⟨.var 0,fun _ _ _ _ => FreeGroup.lift.of.symm⟩
    | some x => exact ⟨.coeff x,fun _ _ _ _ => FreeGroup.lift.of.symm⟩
  | Ci i h =>
    obtain ⟨w,hw⟩ := h
    refine ⟨.inv w,?_⟩
    intro K _ c z
    rw [Word.eval,hw,map_inv]
  | Cm i j h t =>
    obtain ⟨v,hv⟩ := h
    obtain ⟨w,hw⟩ := t
    refine ⟨.mul v w,?_⟩
    intro K _ c z
    rw [Word.eval,hv,hw,map_mul]

theorem raw_image (c : C → F) (y : F)
    (hc : ∀ i, c i ∈ derivedSeries F 1) (hy : y ∈ derivedSeries F 1)
    (a : ℕ) : (derivedSeries _ a).map (raw c y) ≤ derivedSeries F (a+1) := by
  induction a with
  | zero =>
    rintro _ ⟨u,hu,rfl⟩
    clear hu
    induction u using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | Cp i =>
      change raw c y (FreeGroup.of i) ∈ _
      rw [raw,FreeGroup.lift.of]
      cases i
      · exact hy
      · exact hc _
    | Ci _ h => rw [map_inv]; exact inv_mem h
    | Cm _ _ h t => rw [map_mul]; exact mul_mem h t
  | succ n ih =>
    rw [derivedSeries_succ _ (n+1),derivedSeries_succ _ n,map_commutator]
    exact commutator_mono ih ih

theorem spells.deep {w : Word C} {u : FreeGroup (Option C)} (e : spells w u)
    {a : ℕ} (h : u ∈ derivedSeries _ a) : Deep (a+1) w := by
  intro K _ c z hc hz
  rw [e K c z]
  exact raw_image c _ hc (hz 0) a (mem_map_of_mem _ h)

abbrev letters (G : Type) [Group G] : Co G → G := Subtype.val

theorem translate {w : Word (Co G)} {u : P G} (e : spells w u)
    (q : G →* F) (m : G) (x : F) :
    band w (fun i => q (letters G i)) (q m) x = ev q (tr (q m) x 0) u := by
  rw [band,e F]
  have h : raw (fun i => q (letters G i)) (tr (q m) x 0) = ev q (tr (q m) x 0) := by
    apply FreeGroup.ext_hom
    rintro (_|a) <;> rw [raw,ev,FreeGroup.lift.of,FreeGroup.lift.of]
  rw [h]

theorem shift_one (m x : F) : tr m x 0 = 1 ↔ x = m := by
  simp only [tr,zero_add,pow_one,mul_inv_eq_one,mul_eq_left]

theorem forces {w : Word (Co G)} {u : P G} (e : spells w u)
    (q : G →* F) (m : G) (gone : ∀ y, y ≠ 1 → ev q y u = 1)
    {x : F} (h : rel w (fun a => q (letters G a)) (q m) x = 1) :
    x = q m := by
  rw [rel_iff,translate e q] at h
  by_contra ne
  rw [gone _ (mt (shift_one _ _).mp ne),one_mul,inv_one,mul_one] at h
  exact ne h

theorem failure {w : Word (Co G)} {u : P G} (e : spells w u)
    (q : G →* F) (m : G) (gone : ∀ y, y ≠ 1 → ev q y u = 1)
    (bad : ev q 1 u * q m ≠ q m * ev q 1 u) :
    ∀ x, rel w (fun a => q (letters G a)) (q m) x ≠ 1 := by
  intro x h
  have he := forces e q m gone h
  rw [rel_iff,translate e q,(shift_one _ _).mpr he,he] at h
  exact bad (mul_inv_eq_iff_eq_mul.mp h.symm)

theorem success {w : Word (Co G)} {u : P G} (e : spells w u)
    (q : G →* F) (m : G) (h : ev q 1 u = 1) :
    rel w (fun a => q (letters G a)) (q m) (q m) = 1 := by
  rw [rel_iff,translate e q,(shift_one _ _).mpr rfl,h,one_mul,inv_one,mul_one]

end BK.Prescribe
