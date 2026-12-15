import BoundaryKernels.Edge

/-! A map on the two-semicircle model of the circle carrying its oriented
generator to a given loop. This builds the attaching map of the second cell. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

def speed : C(I,I) :=
  ⟨fun t => projIcc 0 1 zero_le_one (2*(t:ℝ)-1),by
    unfold projIcc;exact Continuous.subtype_mk (by fun_prop) _⟩

lemma back_half (t : I) : speed (Grid.line half 0 t) = 0 := by
  change projIcc 0 1 zero_le_one (2 * (Grid.line half 0 t : ℝ) - 1) = _
  rw [linear]
  exact projIcc_of_le_left zero_le_one (by
    change 2 * ((1 - (t:ℝ)) * (1/2) + (t:ℝ) * 0) - 1 ≤ (0:ℝ)
    linarith [t.2.1])

lemma front_half (t : I) : speed (Grid.line half 1 t) = t := by
  change projIcc 0 1 zero_le_one (2 * (Grid.line half 1 t : ℝ) - 1) = _
  have e : 2 * (Grid.line half 1 t : ℝ) - 1 = (t:ℝ) := by
    rw [linear]
    change 2 * ((1 - (t:ℝ)) * (1/2) + (t:ℝ) * 1) - 1 = (t:ℝ)
    ring
  rw [e,projIcc_val]

lemma iz : speed 0 = 0 := by simpa using back_half 1
lemma io : speed 1 = 1 := by simpa using front_half 1

variable {x : X} (p : Path x x)

def wrap : C(Bool × I,X) :=
  ⟨fun u => if u.1 then x else p (speed u.2), by
    have h : Continuous (fun i : Bool => if i then ContinuousMap.const I x else
        p.toContinuousMap.comp speed) := continuous_of_discreteTopology
    have c := (continuous_eval (F := C(I,X))).comp ((h.comp continuous_fst).prodMk continuous_snd)
    convert c using 1
    funext ⟨i,t⟩
    cases i <;> rfl⟩

def trace : C(Circle,X) :=
  glue (roots ()) (roots ()) (.const _ x) (.const _ x) (wrap p)
    (by rintro (_|_) <;> simp [wrap,iz])
    (by rintro (_|_) <;> simp [wrap,io])

lemma trval (i : Bool) (t : I) : trace p (edge (roots ()) (roots ()) (i,t)) =
    if i then x else p (speed t) := rfl

lemma constant_label {a b : X} (q : Path a b) (τ : Frame x) (h : ∀ t, q t = x) :
    label τ q.toContinuousMap = 1 := by
  rw [show q.toContinuousMap = ContinuousMap.const I x from ContinuousMap.ext h,label_const]

theorem exact_trace [PathConnectedSpace X] :
    label (based x) ((trace p).comp around.toContinuousMap) = loop p := by
  let τ := based x
  let r := inc (V (roots ()) (roots ()))
  let l := inc (U (roots ()) (roots ()))
  have n : label τ (((rightLeg () () false).map r.continuous).map
      (trace p).continuous).toContinuousMap = loop p := by
    have e : (((rightLeg () () false).map r.continuous).map
        (trace p).continuous).toContinuousMap = p.toContinuousMap := by
      apply ContinuousMap.ext
      intro t
      change trace p (edge (roots ()) (roots ()) (false,Grid.line half 1 t)) = p t
      rw [trval,front_half];rfl
    rw [e,label_loop τ (based_at _)]
  have b : label τ ((((rightLeg () () true).symm).map r.continuous).map
      (trace p).continuous).toContinuousMap = 1 := constant_label _ _ (fun _ => rfl)
  have c : label τ (((leftLeg () () true).map l.continuous).map
      (trace p).continuous).toContinuousMap = 1 := constant_label _ _ (fun _ => rfl)
  have d : label τ ((((leftLeg () () false).symm).map l.continuous).map
      (trace p).continuous).toContinuousMap = 1 := by
    apply constant_label
    intro t
    change trace p (edge (roots ()) (roots ()) (false,Grid.line half 0 (σ t))) = x
    rw [trval,back_half];exact p.source
  change label τ (around.map (trace p).continuous).toContinuousMap = loop p
  change label τ (((((rightLeg () () false).trans (rightLeg () () true).symm).map r.continuous).trans
    ((((leftLeg () () false).trans (leftLeg () () true).symm).symm).map l.continuous)).map
      (trace p).continuous).toContinuousMap = _
  simp only [Path.trans_symm,Path.symm_symm,Path.map_trans,glue_label,n,b,c,d,mul_one]

theorem attach_loop [PathConnectedSpace X] :
    Saddle (induced (pole (trace p)) x) (loop p) := by
  have h := attach (trace p) x around generates
  rwa [exact_trace] at h

end BK.Geo.Bridge
