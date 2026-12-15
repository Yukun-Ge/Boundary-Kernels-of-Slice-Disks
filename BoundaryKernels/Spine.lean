import BoundaryKernels.Carried

/-! A relative space constructed from the actual split complement and
the loop carried by an attached strip. Reflection here is along the
split complement. There is no claim that this space is a disk exterior. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))

variable (p : Path (o h j).val (o h j).val)
abbrev base := i.comp (forget O)
abbrev first := Bridge.pole (Bridge.trace p)
abbrev transfer := (first h j p).comp (inc (U O))
abbrev twice := (Bridge.R (first h j p) (first h j p)).comp (transfer h j p)
abbrev model := Bridge.J (base i) (twice h j p)
def arrow : C(↥(U O),model h j i p) :=
  (Bridge.R (base i) (twice h j p)).comp (twice h j p)
abbrev beta := induced (base i) (o h j)
abbrev result := induced (arrow h j i p) (o h j)

variable [PathConnectedSpace O] [PathConnectedSpace Y]

theorem compute (r : Attach.Pre (Pi1 (o h j))) (hp : loop p = identify h j r) :
    ∃ e : presented (cap (beta h j i) r) ≃* Pi1 (arrow h j i p (o h j)),
      ∀ t, e (old _ (beta h j i t)) = result h j i p t := by
  letI := pc h
  letI := pc_new h j
  letI := Bridge.whole (Bridge.trace p)
  letI := Bridge.joint (first h j p) (first h j p) (o h j).val
  have hs := Bridge.attach_loop p
  rw [hp] at hs
  obtain ⟨e,he⟩ := presentation _ _ (birth h j).1 (birth h j).2 _ r hs
  let f := MulEquiv.ofBijective _ (Bridge.reflected (first h j p) (o h j).val
    (Bridge.onto (Bridge.trace p) _) (transfer h j p (o h j)))
  refine Bridge.cap_trace (o h j) r (base i) (twice h j p) (e.trans f) ?_
  intro t
  rw [MulEquiv.trans_apply,he]
  unfold twice transfer
  rw [induced_comp,induced_comp]
  rfl

def Shows (g : Pi1 (o h j)) (w : Attach.Pre (Pi1 (o h j))) : Prop :=
  ∃ (A : Path (o h j) (far j)) (m : Path (far j) (far j))
    (γ : Path (Fusion.start j) (Fusion.stop j)),
    mu h j A m = g ∧ Fusion.Attached j γ ∧
    bandClass h j A γ = identify h j w ∧ p = attaching h j m γ

theorem realize (g : Pi1 (o h j)) (w : Attach.Pre (Pi1 (o h j))) :
    ∃ p, Shows h j p g w ∧
    ∃ e : presented (cap (beta h j i) (wordRel g w)) ≃* Pi1 (arrow h j i p (o h j)),
      ∀ t, e (old _ (beta h j i t)) = result h j i p t := by
  letI := pc h
  let A := PathConnectedSpace.somePath (o h j) (far j)
  obtain ⟨m,hm⟩ := loop_rep ((along (route A)).symm g)
  have hm' : mu h j A m = g := by rw [mu,hm,MulEquiv.apply_symm_apply]
  obtain ⟨γ,hγ,hw⟩ := pick h j A w
  refine ⟨_,⟨A,m,γ,hm',hγ,hw,rfl⟩,compute h j i _ _ ?_⟩
  rw [relation h j A m γ w hw,hm']
end BK.Geo.Split
