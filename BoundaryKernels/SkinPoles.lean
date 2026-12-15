import BoundaryKernels.SkinProjected

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Grid

def side (b : Bool) (p : W) : Prop := 0 ≤ p.2 ∧ (b = true → p.2 = 0)
def quad (b : Bool) (p : W) : Prop := Q p ≤ 1 ∧ (b = true → Q p = 1)
def H (b : Bool) (A : Set W) : Set W := {p | side b p ∧ p ∉ A}
def Y (b : Bool) (A : Set W) : Set W := {p | quad b p ∧ p ∉ turn '' A}
variable {A : Set W} {d : C(Disc,W)} (b : Bool)
def omitPole (b : Bool) (A : Set W) : Set (Y b A) := {x | x.val ≠ south}
lemma passes {p : W} (n : p ≠ south) : quad b (turn p) ↔ side b p := by
  simp only [quad,side,(bounds n).1,(bounds n).2.1]

def stereographic (δ : ProperDisk A d) : ↥(H b A) ≃ₜ omitPole b A where
  toFun x := by
    have n := above x.property.1.1
    exact ⟨⟨turn x.val,(passes b n).mpr x.property.1,fun k => x.property.2 ((mem δ n).mp k)⟩,
      avoids n⟩
  invFun x := by
    have n : x.val.val ≠ south := x.property
    exact ⟨turn x.val.val,(passes b (avoids n)).mp (by rw [invol n];exact x.val.property.1),
      fun k => x.val.property.2 ⟨_,k,invol n⟩⟩
  left_inv x := Subtype.ext (invol (above x.property.1.1))
  right_inv x := Subtype.ext (Subtype.ext (invol x.property))
  continuous_toFun := by
    apply Continuous.subtype_mk;apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x =>
      (cont (above x.property.1.1)).comp continuousAt_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x =>
      (cont x.property).comp (f:=fun v : omitPole b A => v.val.val) (show ContinuousAt (fun v : omitPole b A => v.val.val) x from by fun_prop)

def outmap (δ : ProperDisk A d) : C(↥(H b A),↥(Y b A)) :=
  (inc (omitPole b A)).comp (stereographic b δ : C(↥(H b A),↥(omitPole b A)))
def send (p : W) := -turn p
def get (p : W) := turn (-p)
lemma negQ (p : W) : Q (-p) = Q p := by simp [Q]
lemma exchange {p : W} (n : p ≠ south) : quad b (send p) ↔ side b p := by
  unfold send quad
  rw [negQ]
  exact passes b n
lemma back_get {p : W} (n : p ≠ south) : get (send p) = p := by
  rw [get,send,neg_neg,invol n]
lemma send_get {p : W} (n : -p ≠ south) : send (get p) = p := by
  rw [send,get,invol n,neg_neg]
lemma at_zero : send 0 = south := by
  ext <;> norm_num [send,turn,d_eq,south]
lemma pole {p : W} (n : p ≠ south) : send p = south ↔ p = 0 := by
  refine ⟨fun k => ?_,fun h => by rw [h,at_zero]⟩
  have h := back_get (above (p:=0) le_rfl)
  rw [at_zero] at h
  exact (back_get n).symm.trans ((congrArg get k).trans h)

def patch (b : Bool) (r : ℝ) : Set W := {p | side b p ∧ ‖p‖ < r}
def hole (b : Bool) (r : ℝ) : Set W := {p | p ∈ patch b r ∧ p ≠ 0}
def V (b : Bool) (A : Set W) (r : ℝ) : Set (Y b A) :=
  {y | -y.val ≠ south ∧ ‖get y.val‖ < r}
lemma get_near {p : W} (n : -p ≠ south) : ContinuousAt get p :=
  (cont n).comp continuousAt_id.neg
lemma op (A : Set W) {r : ℝ} (k : 0 < r) : OpenPair (omitPole b A) (V b A r) := by
  refine ⟨isOpen_ne_fun continuous_subtype_val continuous_const,?_,fun x => ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x h
    exact inter_mem ((isOpen_ne_fun continuous_subtype_val.neg continuous_const).mem_nhds h.1)
      (((get_near h.1).comp continuousAt_subtype_val).norm.eventually (gt_mem_nhds h.2))
  by_cases e : x.val = south
  · have j := back_get (above (p:=0) le_rfl)
    rw [at_zero] at j
    right
    change -x.val ≠ south ∧ ‖get x.val‖ < r
    rw [e,j,norm_zero]
    exact ⟨above (by norm_num [south]),k⟩
  exact Or.inl e

lemma radius_exists (δ : ProperDisk A d) : ∃ r : ℝ, 0 < r ∧
    ∀ p : W, ‖p‖ < r → send p ∉ turn '' A := by
  have c : ContinuousAt send 0 := (cont (above (p:=0) le_rfl)).neg
  have e := c.preimage_mem_nhds ((closed_image δ).isOpen_compl.mem_nhds
    (show send 0 ∈ (turn '' A)ᶜ by rw [at_zero];exact misses δ))
  obtain ⟨r,k,u⟩ := Metric.mem_nhds_iff.mp e
  exact ⟨r,k,fun p h => u (by simpa [Metric.mem_ball] using h)⟩

end Ball

end BK.Geo.Skin
