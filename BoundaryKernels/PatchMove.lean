import BoundaryKernels.Drift

/-! Compact changes in an open chart extend to the full ambient
space by the identity. Both directions are continuous, also at the
frontier of the chart. -/
noncomputable section
open scoped Classical
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
def patch (q : X → Y) (e : X ≃ₜ X) (y : Y) :=
  if _ : y ∈ range q then q (e (Function.invFun q y)) else y
variable {q : X → Y} (h : IsOpenEmbedding q) (e : X ≃ₜ X)
include h in
lemma patch_in (x : X) : patch q e (q x) = q (e x) := by
  rw [patch,dif_pos (mem_range_self x),Function.leftInverse_invFun h.injective x]
omit [TopologicalSpace Y] in
lemma patch_out {y : Y} (b : y ∉ range q) : patch q e y = y := by rw [patch,dif_neg b]

include h in
lemma retract : Function.LeftInverse (patch q e.symm) (patch q e) := by
  intro y
  by_cases z : y ∈ range q
  · obtain ⟨x,rfl⟩ := z
    rw [patch_in h,patch_in h,e.symm_apply_apply]
  rw [patch_out e z,patch_out _ z]

variable [T2Space Y] {K : Set X} (k : IsCompact K) (f : ∀ x ∉ K, e x = x)
include h k f in
lemma continuous_patch : Continuous (patch q e) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases z : y ∈ range q
  · obtain ⟨x,rfl⟩ := z
    apply h.continuousAt_iff.mp
    have eq : patch q e ∘ q = q ∘ e := funext (patch_in h e)
    rw [eq]
    exact (h.continuous.comp e.continuous).continuousAt
  apply continuousAt_id.congr_of_eventuallyEq
  have n : y ∉ q '' K := fun u => z (image_subset_range _ _ u)
  filter_upwards [(k.image h.continuous).isClosed.isOpen_compl.mem_nhds n] with v hv
  by_cases a : v ∈ range q
  · obtain ⟨r,rfl⟩ := a
    have r0 : r ∉ K := fun b => hv (mem_image_of_mem q b)
    rw [patch_in h, f r r0]
    rfl
  exact patch_out e a

def spread (h : IsOpenEmbedding q) (e : X ≃ₜ X) (k : IsCompact K)
    (f : ∀ x ∉ K, e x = x) : Y ≃ₜ Y where
  toFun := patch q e
  invFun := patch q e.symm
  left_inv := retract h e
  right_inv := retract h e.symm
  continuous_toFun := continuous_patch h e k f
  continuous_invFun := continuous_patch h e.symm k (fun x b => e.symm_apply_eq.mpr (f x b).symm)

lemma spread_in (x : X) : spread h e k f (q x) = q (e x) := patch_in h e x
lemma spread_out {y : Y} (b : y ∉ range q) : spread h e k f y = y := patch_out e b
end

def field (w : Width) : Set P :=
  (((Icc (-2) 2 ×ˢ Icc (-w.val) w.val) ×ˢ Icc (-2) 2) ×ˢ univ)
lemma finite_field (w : Width) : IsCompact (field w) :=
  ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_univ

def atChart (q : E → E) : P → P := Prod.map q id
lemma opened {q : E → E} (h : IsOpenEmbedding q) : IsOpenEmbedding (atChart q) :=
  h.prodMap (Homeomorph.refl I).isOpenEmbedding
def carry (e : P ≃ₜ P) (S : Set P) := {p | e.symm p ∈ S}
lemma carried (e : P ≃ₜ P) (S : Set P) (p : P) : e p ∈ carry e S ↔ p ∈ S := by
  simp only [carry,mem_setOf_eq,Homeomorph.symm_apply_apply]
def restrict (e : P ≃ₜ P) (S : Set P) : ↥S ≃ₜ carry e S :=
  e.subtype (fun p => (carried e S p).symm)
end BK.Geo.Round
