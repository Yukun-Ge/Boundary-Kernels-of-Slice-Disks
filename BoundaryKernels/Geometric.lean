import BoundaryKernels.BasedEnds
import BoundaryKernels.Marking

/-! From a prescribed word to a literal single-saddle trace, reflected
and capped. Separate the marked conclusion using the constructed loops
from the additional identification with specified peripheral generators. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable (a : Cuff.Box (space O))

open CategoryTheory
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
variable (A : Path (o h j) (far j)) (γ : Path (Fusion.start j) (Fusion.stop j))
  (l : Path (Fusion.start j) a.centre) (r : Path (Fusion.stop j) a.centre)

variable (w : Attach.Pre (Pi1 (o h j)))

def Drawn : Prop :=
  OnBand j a γ ∧ Pieces γ l r ∧ bandClass h j A γ = identify h j w

theorem draw : ∃ a γ l r, Drawn h j a A γ l r w := by
  obtain ⟨p,hp,e⟩ := pick h j A w
  obtain ⟨b,hb⟩ := box_of_band (straight h) hp
  obtain ⟨u,v,s⟩ := halves p (midpoint j b p hb)
  exact ⟨b,p,u,v,hb,s,e⟩

variable [PathConnectedSpace O]
variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y))

def Computes (u : Attach.Pre (Pi1 (o h j))) : Prop :=
  Same ((old (cap (beta h j i) u)).comp (boundaryGroup h j i)) (boundaryEnd h j a i)

theorem trace (t : Drawn h j a A γ l r w) :
    Computes h j a i (actual h j a A l r w) :=
  capped h j a i (way h j a r) _ (equation h j a A γ l r w t.2.2 t.2.1)

theorem geometric :
    ∃ a γ l r,
      Drawn h j a A γ l r w ∧
      Saddle (induced a.initial a.bottom) a.rel ∧
      Function.Surjective (induced (upper h a) a.top) ∧
      Computes h j a i (actual h j a A l r w) := by
  obtain ⟨a,γ,l,r,t⟩ := draw h j A w
  letI := pc_new h j
  exact ⟨a,γ,l,r,t,a.handle.2.2.1,upper_onto h j a,trace h j a A γ l r w i t⟩

/-- Precisely the two extra loop identifications used below. -/
def Matches (g : Pi1 (o h j)) : Prop :=
  Xend h j a r = fresh h j ∧ Mend h j a A l = add h j g

theorem fixed_ends {g : Pi1 (o h j)} (t : Drawn h j a A γ l r w) (m : Matches h j a A l r g) :
    Computes h j a i (wordRel g w) := by
  have H := trace h j a A γ l r w i t
  have b (x : Attach.Pre (Pi1 (o h j))) : readBack h j (identify h j x) = x :=
    (MulEquiv.ofBijective (identify h j) (free_product h j)).symm_apply_apply _
  have t1 : readBack h j (Xend h j a r) = Attach.fresh :=
    (congrArg (readBack h j) (m.1.trans (fresh_value _ _).symm)).trans (b _)
  have e : identify h j (Monoid.Coprod.inl g) = add h j g := by simp [identify,substitute]
  have t2 : readBack h j (Mend h j a A l) = Monoid.Coprod.inl g :=
    (congrArg (readBack h j) (m.2.trans e.symm)).trans (b _)
  rw [actual,t1,t2] at H
  exact H

end BK.Geo.Split
