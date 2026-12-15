import BoundaryKernels.Clock
import BoundaryKernels.QuadHeight
import BoundaryKernels.MarkedEnds
import Mathlib.Topology.TietzeExtension

/-! The flat event is homeomorphic relative to both end levels to
one with a quadratic height over the tile. The boundary formula also
records the incoming and outgoing curtains, including the corners. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Timing
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Split Cuff

structure Schedule (q : E → E) (i : Bool) extends Clock E where
  time : ∀ p ∈ tile, val (q p) = height i (p.1.1,p.2)

theorem schedule {q : E → E} (i : Bool) (hc : Continuous q) (hi : Function.Injective q) :
    Nonempty (Schedule q i) := by
  letI : CompactSpace tile := isCompact_iff_compactSpace.mp Cuff.compact
  let e : tile → E := fun p => q p.val
  have he : IsClosedEmbedding e := (hc.comp continuous_subtype_val).isClosedEmbedding
    (fun _ _ h => Subtype.ext (hi h))
  let f : C(↥tile,ℝ) := ⟨fun p => height i (p.val.1.1,p.val.2),
    (heights i).continuous.comp (continuous_subtype_val.fst.fst.prodMk continuous_subtype_val.snd)⟩
  have hf (p : tile) : f p ∈ Ioo (0:ℝ) 1 := bounds i p.property.1 p.property.2.2
  obtain ⟨g,hg,eq⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding hf
    (Set.nonempty_Ioo.mpr zero_lt_one) he
  exact ⟨⟨⟨g,hg⟩,fun p hp => congrFun eq (⟨p,hp⟩ : tile)⟩⟩

def place (p : E) : E := ((2+p.1.1,p.1.2),p.2)
lemma place_inj : Function.Injective place := by
  rintro ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩ e
  simpa [place] using e

def birth := Classical.choice (schedule (q:=place) true (by unfold place;fun_prop) place_inj)

variable {O : Set E} (h : Old O) (a : Cuff.Box (space O))
def saddle := Classical.choice (schedule false a.emb.continuous a.emb.injective)

def Shape (T : Set (E × I)) (q : E → E) (i : Bool) :=
  ∀ x y z : ℝ, x ∈ Icc (-1) 1 → z ∈ Icc (-1) 1 → ∀ t : I,
    (q ((x,y),z),t) ∈ T ↔ y ≠ 0 ∨
      ((t:ℝ) < height i (x,z) ∧ (i = true ∨ Thin x)) ∨
      (height i (x,z) < t ∧ Thin z ∧ (i = false ∨ Thin x))

abbrev first := tilted birth.toClock (scene h)
abbrev secondEvent := tilted (saddle a).toClock a.step

theorem born : Shape (first h) place true := by
  intro x y z hx hz t
  let p : E := ((x,y),z)
  have u : place p ∈ O := h.empty _ (show (1:ℝ)/2 < 2+x by linarith [hx.1])
  have c : Clear (place p) ↔ y ≠ 0 := by
    refine ⟨?_,fun e => Or.inl e⟩
    rintro (v|v)
    · exact v
    change 2+x < 1 ∨ 3 < 2+x ∨ z < -1 ∨ 1 < z at v
    rcases v with v|v|v|v <;> linarith [hx.1,hx.2,hz.1,hz.2]
  have b : In (place p) ↔ Thin x ∧ Thin z := by
    change (1 < 2+x ∧ 2+x < 3 ∧ -1 < z ∧ z < 1) ↔ _
    unfold Thin
    constructor
    · rintro ⟨l,r,e⟩;exact ⟨⟨by linarith,by linarith⟩,e⟩
    · rintro ⟨⟨l,r⟩,e⟩;exact ⟨by linarith,by linarith,e⟩
  change (place p ∈ O ∧ Clear (place p)) ∨ ((t:ℝ) < birth.val (place p) ∧ place p ∈ O) ∨
    (birth.val (place p) < t ∧ place p ∈ O ∧ (Clear (place p) ∨ In (place p))) ↔ _
  rw [c,b]
  by_cases w : y = 0
  · have e : birth.val (place p) = height true (x,z) := birth.time p ⟨hx,w,hz⟩
    rw [e];simp only [u,w,ne_eq,Bool.true_eq_false];tauto
  simp [w,u]

theorem fusion : Shape (secondEvent a) a.q false := by
  intro x y z hx hz t
  let p : E := ((x,y),z)
  have n : ¬ Wide x := by rintro (l|r) <;> linarith [hx.1,hx.2]
  have m : miss p ↔ y ≠ 0 := or_iff_left n
  by_cases w : y = 0
  · have tp : p ∈ tile := ⟨hx,w,hz⟩
    have ct : (saddle a).val (a.q p) = height false (x,z) := (saddle a).time _ tp
    have l : a.q p ∉ a.Z := fun v => v.2 (mem_image_of_mem _ tp)
    have r : a.q p ∈ a.B ↔ Thin z := by
      change a.q p ∈ a.Z ∨ a.q p ∈ a.q '' slab ↔ _
      rw [or_iff_right l,a.imageQ];rfl
    change a.q p ∈ a.Z ∨ ((t:ℝ) < (saddle a).val (a.q p) ∧ a.q p ∈ space O) ∨
      ((saddle a).val (a.q p) < t ∧ a.q p ∈ a.B) ↔ _
    rw [or_iff_right l,ct,r,a.links,m]
    simp [w,p]
  exact iff_of_true (.inl ((a.localZ p).mpr (.inl (.inl w)))) (.inl w)

end BK.Geo.Timing
