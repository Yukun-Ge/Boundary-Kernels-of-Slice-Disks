import BoundaryKernels.Retimed
import BoundaryKernels.LocalWinding

/-! The common word, both markings, the local quadratic graphs and
the marked group of the retimed double. Edges still have corners. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Timing
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Cuff Split

def NormalForm (S : Set (E × I)) (q : E → E) (i : Bool) : Prop :=
  Shape S q i ∧
  (∀ x y z : ℝ, Thin x → Thin z → ∀ t : I,
    (q ((x,y),z),t) ∉ S ↔ y = 0 ∧ (t:ℝ) = height i (x,z)) ∧
  ContDiff ℝ ∞ (height i) ∧
  (∀ p, fderiv ℝ (height i) p = 0 ↔ p = 0) ∧
  (∀ p, Function.Injective (fderiv ℝ (fderiv ℝ (height i)) p)) ∧
  ∀ p v : D, fderiv ℝ (fderiv ℝ (height i)) p v v = (Ends.s i * v.1^2 + v.2^2)/4

lemma normal_form {S : Set (E × I)} {q : E → E} {i : Bool} (H : Shape S q i) :
    NormalForm S q i := by
  refine ⟨H,?_,heights i,critical i,fun p => by rw [second];exact nondegenerate i,signature i⟩
  intro x y z hx hz t
  rw [H x y z ⟨hx.1.le,hx.2.le⟩ ⟨hz.1.le,hz.2.le⟩]
  simp only [hx,hz,or_true,and_true,not_or,not_ne_iff,not_lt]
  exact and_congr_right fun _ => ⟨fun p => le_antisymm p.2 p.1,fun p => ⟨p.ge,p.le⟩⟩

end BK.Geo.Timing

noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
  (b : Room O d) (A : Path (o h j) (far j))
open Timing
variable [PathConnectedSpace O]
variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y))
local notation "B₀" => Pi1 (anchorOld h j)
local notation "G₀" => Pi1 (i (anchorOld h j))
local notation "ι" => boundaryGroup h j i
local notation "μ" => peripheral h j b A
local notation "m₀" => (boundaryGroup h j i) (peripheral h j b A)

theorem Same.chain {B G T U : Type} [Group B] [Group G] [Group T] [Group U]
    {f : B →* G} {g : B →* T} {k : B →* U} (l : Same f g) (r : Same g k) : Same f k := by
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  exact ⟨u.trans v,fun x => (congrArg v (hu x)).trans (hv x)⟩

abbrev graphEnd (a : Cuff.Box (space O)) := actualMap h a i j

def GraphModel (w : Attach.Pre B₀) (a : Cuff.Box (space O)) : Prop :=
  (Realized h j b A i w a ∧
    NormalForm (Timing.first h) place true ∧ NormalForm (secondEvent a) a.q false ∧
    (∃ e : closed h a i ≃ₜ total h a i, ∀ x, e (finalMap h a i x) = finalArrow h a i x)) ∧
  Same ((old (cap ι (wordRel μ w))).comp ι) (graphEnd h j i a)

omit [PathConnectedSpace Y] in
theorem Realized.graph {w : Attach.Pre B₀} {a : Cuff.Box (space O)}
    (H : Realized h j b A i w a) : GraphModel h j b A i w a :=
  ⟨⟨H,normal_form (Timing.born h),normal_form (Timing.fusion a),
    moveCap h a i,boundary_eq h a i⟩,H.2.chain (compare_maps h a i j)⟩

theorem quadratic (w : Attach.Pre B₀) : ∃ a, GraphModel h j b A i w a := by
  obtain ⟨a,H⟩ := unslit h j b A i w
  exact ⟨a,Realized.graph h j b A i H⟩

/-- No cap, word or marking equations are inputs to the choice of gap and whisker.
The band can be chosen before the cap. -/
theorem product_model :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d) (A : Path (o h j) (far j)),
      ∀ w : Attach.Pre (Pi1 (anchorOld h j)), ∃ a, ∀ {Z : Type}
        [TopologicalSpace Z] [PathConnectedSpace Z] (k : C(↥O,Z)),
          GraphModel h j b A k w a := by
  obtain ⟨d,j,b,H⟩ := simultaneous h
  letI := pc h
  let A : Path (o h j) (far j) := PathConnectedSpace.somePath _ _
  refine ⟨d,j,b,A,fun w => ?_⟩
  obtain ⟨a,ha⟩ := H A w
  exact ⟨a,fun {_} _ _ k => Realized.graph h j b A k (ha k)⟩

theorem specified (z : B₀) :
    ∃ A' : Path (o h j) (far j), peripheral h j b A' = z * μ * z⁻¹ ∧
      ∀ w : Attach.Pre B₀, ∃ a, GraphModel h j b A' i w a := by
  obtain ⟨A',e⟩ := conjugate h j b A z
  exact ⟨A',e,quadratic h j b A' i⟩

end BK.Geo.Split
