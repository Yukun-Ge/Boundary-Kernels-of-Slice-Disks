import BoundaryKernels.SkinNeat

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Round

structure Seed (O : Set E) where
  c : Cap O
  d : C(Disc,W)
  good : Ready c d
  conn : PathConnectedSpace c.openPart

def RegularDisk (O : Set E) (B : Set W) (f : C(Disc,W)) : Prop :=
  Proper B f ∧ (∀ p, Q p = 1 → (p ∈ B ↔ p ∈ link O)) ∧
    (∀ p ∈ B, Q p < 1 → RegularAt B p) ∧
    (∀ p ∈ B, Q p = 1 → NeatAt B p)

variable {O : Set E}
namespace Seed
variable (X : Seed O)
abbrev locus := turn '' X.c.core
def disk := charted X.good.1
def edgeMap := inclusion (O:=O) X.c.trace X.good.1
abbrev raw (x : O) := induced X.c.initial x
abbrev arrow (x : O) := induced X.edgeMap (foot O x)

theorem regular : RegularDisk O X.locus X.disk :=
  ⟨proper X.good.1,fun _ => trace_eq X.c.trace X.good.1,ball_inside X.good.1 X.good.2.2.2,
   neat X.good⟩
theorem connected : PathConnectedSpace (exterior X.c.core) := by
  letI : PathConnectedSpace (outsideSet X.c.core) := X.conn
  exact (bulk_isom X.good.1).1

def bulk (x : O) : Pi1 (X.c.initial x) ≃* Pi1 (X.edgeMap (foot O x)) := by
  letI : PathConnectedSpace (outsideSet X.c.core) := X.conn
  exact MulEquiv.ofBijective (induced (pushIn X.good.1) (X.c.initial x))
    ((bulk_isom X.good.1).2 _)

theorem triangle (x : O) (t : Pi1 x) :
    X.bulk x (X.raw x t) = X.arrow x (induced (foot O) x t) :=
  commutes X.c.trace X.good.1 x t

variable (h : Old O) [PathConnectedSpace O] {r : ℝ}
    (j : Fusion.Gap (space O) r) (m : Design O)
def produce (h : Old O) {r : ℝ} (j : Fusion.Gap (space O) r) (m : Design O)
    (s : Surface m X.c X.d) : Seed O where
  c := outputCap m X.c
  d := (as_cap _ _ s).choose
  good := by
    refine ⟨(as_cap _ _ s).choose_spec.1,X.good.2.1,⟨1/4,by norm_num,?_⟩,s.2.2.2.2.1⟩
    intro x t u v
    change (x,t) ∉ removed m.c m.a X.c ↔ _
    rw [s.2.2.2.2.2 x t u v,not_not]
  conn := by
    letI := X.conn
    exact body_pc h j m X.c

def Construction (X Z : Seed O) (m : Design O) : Prop :=
  Surface m X.c X.d ∧ Z.c.core = removed m.c m.a X.c ∧
  RegularDisk O Z.locus Z.disk ∧ (∀ z : Rim, Z.disk (bd z) = X.disk (bd z)) ∧
  PathConnectedSpace (exterior Z.c.core)

theorem built (s : Surface m X.c X.d) : Construction X (X.produce h j m s) m := by
  let Z := X.produce h j m s
  exact ⟨s,rfl,Z.regular,fun z => congrArg turn ((as_cap _ _ s).choose_spec.2 z),Z.connected⟩
end Seed

variable (X : Seed O) [PathConnectedSpace O]
include X in
theorem common (x : O) : Bijective (induced (foot O) x) :=
  (rim_isom X.c.trace X.good.1).2 x
end Ball

end BK.Geo.Skin
