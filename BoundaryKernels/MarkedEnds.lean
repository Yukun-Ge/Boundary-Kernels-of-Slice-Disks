import BoundaryKernels.MoveLoops
import BoundaryKernels.RealCase

/-! Simultaneous based meridian matching, with quantifiers in the
order gap, whisker, old triangle, word, then one chart and its core. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
  (b : Room O d) (A : Path (o h j) (far j))

def meridian := mu h j A (oldTriangle j b)

theorem both_ends {a : Cuff.Box (space O)} {γ : Path (Fusion.start j) (Fusion.stop j)}
    {l : Path (Fusion.start j) a.centre} {r : Path (Fusion.stop j) a.centre}
    (c : OnBand j a γ) (t : Pieces γ l r) (H : Controlled d a) :
    Matches h j a A l r (meridian h j b A) := by
  have L : along (route l) a.leftLoop = loop (triangle j false b) :=
    match_end j a false b H l (core j a c (fun u => ⟨_,t.1 u⟩))
  have R : along (route r) a.rightLoop = loop (triangle j true b) :=
    match_end j a true b H r (core j a c (fun u => ⟨_,t.2.1 u⟩))
  constructor
  · unfold Xend
    rw [R,new_map]
  · unfold Mend meridian mu add entrance
    rw [L,along_map,old_map]
    rfl

theorem draw_marked (w : Attach.Pre (Pi1 (o h j))) :
    ∃ a γ l r, Drawn h j a A γ l r w ∧ Matches h j a A l r (meridian h j b A) ∧
      Tubular.SmoothBox a := by
  obtain ⟨a,γ,l,r,t,H⟩ := controlled_draw j h A w
  exact ⟨a,γ,l,r,t,both_ends h j b A t.1 t.2.1 H,H.1⟩

variable [PathConnectedSpace O]
variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y))

def Marked (g : Pi1 (o h j)) (w : Attach.Pre (Pi1 (o h j))) (a : Cuff.Box (space O)) : Prop :=
  (∃ γ l r, Drawn h j a A γ l r w ∧ Matches h j a A l r g) ∧
  Tubular.SmoothBox a ∧ Saddle (induced a.initial a.bottom) a.rel ∧
  Function.Surjective (induced (upper h a) a.top) ∧ Computes h j a i (wordRel g w)

theorem marked_geometry (w : Attach.Pre (Pi1 (o h j))) :
    ∃ a, Marked h j A i (meridian h j b A) w a := by
  obtain ⟨a,γ,l,r,t,m,S⟩ := draw_marked h j b A w
  letI := pc_new h j
  exact ⟨a,⟨γ,l,r,t,m⟩,S,a.handle.2.2.1,upper_onto h j a,fixed_ends h j a A γ l r _ i t m⟩

theorem all_marked :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d) (A : Path (o h j) (far j)),
      ∀ w : Attach.Pre (Pi1 (o h j)), ∃ a, Marked h j A i (meridian h j b A) w a := by
  obtain ⟨d,j,b⟩ := room h
  letI := pc h
  exact ⟨d,j,b,PathConnectedSpace.somePath _ _,marked_geometry h j b _ i⟩

theorem axis_marked :
    ∃ (d : ℝ) (j : Fusion.Gap (space axisFree) d) (b : Room axisFree d)
      (A : Path (o axisOld j) (far j)), ∀ w : Attach.Pre (Pi1 (o axisOld j)),
      ∃ a, Marked axisOld j A (ContinuousMap.id axisFree) (meridian axisOld j b A) w a :=
  all_marked axisOld (ContinuousMap.id axisFree)

end BK.Geo.Split
