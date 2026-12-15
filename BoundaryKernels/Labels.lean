import BoundaryKernels.Rectangles
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! Assign group elements to paths by closing with chosen routes.
The two ends have their own closing paths. This permits comparison
inside an overlap without imposing a common basepoint on every segment. -/
noncomputable section
open scoped unitInterval
open CategoryTheory
namespace BK.Geo.Grid
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group F]
  {o x y z : X}

abbrev Frame (o : X) := ∀ t : X, Route o t

def close (τ : Frame o) (a : Route x y) : Pi1 o :=
  τ x ≫ a ≫ Groupoid.inv (τ y)

theorem close_comp (τ : Frame o) (a : Route x y) (b : Route y z) :
    close τ (a ≫ b) = close τ a * close τ b := by
  change τ x ≫ (a ≫ b) ≫ Groupoid.inv (τ z) =
    (τ x ≫ a ≫ Groupoid.inv (τ y)) ≫ τ y ≫ b ≫ Groupoid.inv (τ z)
  simp [Groupoid.inv_eq_inv]

theorem close_id (τ : Frame o) (x : X) : close τ (𝟙 (FundamentalGroupoid.mk x)) = 1 := by
  change τ x ≫ 𝟙 _ ≫ Groupoid.inv (τ x) = 𝟙 _
  simp

theorem close_loop (τ : Frame o) (h : τ o = 𝟙 _) (a : Pi1 o) :
    close τ (a : Route o o) = a := by
  change τ o ≫ (a : Route o o) ≫ Groupoid.inv (τ o) = (a : Route o o)
  simp [h,Groupoid.inv_eq_inv]

def raw (p : C(I,X)) : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩

def label (τ : Frame o) (p : C(I,X)) : Pi1 o := close τ (route (raw p))

theorem label_path (τ : Frame o) (p : Path x y) :
    label τ p.toContinuousMap = close τ (route p) := by
  obtain ⟨p,rfl,rfl⟩ := p
  rfl

theorem label_const (τ : Frame o) (x : X) : label τ (ContinuousMap.const I x) = 1 :=
  close_id τ x

theorem label_loop (τ : Frame o) (h : τ o = 𝟙 _) (p : Path o o) :
    label τ p.toContinuousMap = loop p := (label_path τ p).trans (close_loop τ h _)

theorem label_via {u v : Y} (τ : Frame o) (f : C(Y,X)) (p : Path u v) :
    label τ (f.comp p.toContinuousMap) = close τ (travel f (route p)) :=
  label_path τ (p.map f.continuous)

def seg (a b : I) : Path a b := ⟨line a b,at0 _ _,at1 _ _⟩

theorem label_split (τ : Frame o) (p : C(I,X)) (a b c : I) :
    label τ (part p a b) * label τ (part p b c) = label τ (part p a c) := by
  letI : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0,⟨le_rfl,zero_le_one⟩⟩
  have h : route ((seg a b).trans (seg b c)) = route (seg a c) :=
    Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)
  have e (s t : I) : label τ (part p s t) = close τ (travel p (route (seg s t))) :=
    label_via τ p (seg s t)
  rw [e,e,e,← close_comp,← travel_trans,← route_trans,h]

def hor (s : I) : Path (s,(0 : I)) (s,(1 : I)) :=
  ⟨⟨fun t => (s,t),by fun_prop⟩,rfl,rfl⟩
def ver (t : I) : Path ((0 : I),t) ((1 : I),t) :=
  ⟨⟨fun s => (s,t),by fun_prop⟩,rfl,rfl⟩

theorem label_flat (τ : Frame o) (H : C(I × I,X)) :
    label τ (row H 0) * label τ (col H 1) =
      label τ (col H 0) * label τ (row H 1) := by
  letI : ContractibleSpace (I × I) := (Homeomorph.Set.prod I I).contractibleSpace_iff.mp
    (((convex_Icc (𝕜 := ℝ) 0 1).prod (convex_Icc (𝕜 := ℝ) 0 1)).contractibleSpace
      ⟨(0,0),⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩)
  have h : route ((hor 0).trans (ver 1)) = route ((ver 0).trans (hor 1)) :=
    Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)
  have hr (s : I) : label τ (row H s) = close τ (travel H (route (hor s))) :=
    label_via τ H (hor s)
  have hc (t : I) : label τ (col H t) = close τ (travel H (route (ver t))) :=
    label_via τ H (ver t)
  rw [hr,hc,hc,hr,← close_comp,← close_comp,← travel_trans,← travel_trans,
      ← route_trans,← route_trans,h]

/-- A weight on a whole patch, before gluing. -/
structure Rule (X F : Type) [TopologicalSpace X] [Group F] where
  val : C(I,X) → F
  point : ∀ x, val (ContinuousMap.const I x) = 1
  split : ∀ (p : C(I,X)) (a b c : I), val (part p a b) * val (part p b c) = val (part p a c)
  flat : ∀ H : C(I × I,X),
    val (row H 0) * val (col H 1) = val (col H 0) * val (row H 1)

def readFrame (τ : Frame o) (f : Pi1 o →* F) : Rule X F where
  val p := f (label τ p)
  point x := by rw [label_const,map_one]
  split p a b c := by rw [← map_mul,label_split]
  flat H := by rw [← map_mul,← map_mul,label_flat]

/-- A function on endpoints suffices to label the simply connected side.
It need not be continuous. Its values distinguish different feet of a handle. -/
def potential (g : X → F) : Rule X F where
  val p := (g (p 0))⁻¹ * g (p 1)
  point x := inv_mul_cancel _
  split p a b c := by simp [mul_assoc]
  flat H := by simp [row,col,mul_assoc]

end BK.Geo.Grid

