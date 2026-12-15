import BoundaryKernels.Mouth
import BoundaryKernels.Fit

/-! Split the very same core path at the centre of the surgery chart.
The parameter-level splitting is performed before passage to π₁. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable (a : Cuff.Box (space O))

open CategoryTheory
open scoped ContDiff

section
variable {X : Type} [TopologicalSpace X] {x y z : X}
def Pieces (p : Path x y) (l : Path x z) (r : Path y z) :=
  (∀ t, l t = p (Grid.line 0 Bridge.half t)) ∧
  (∀ t, r t = p (Grid.line 1 Bridge.half t)) ∧ route p = route l ≫ Groupoid.inv (route r)

theorem casting {s t : X} {u v : Path x y} (e : u.Homotopic v) (l : s = x) (r : t = y) :
    (u.cast l r).Homotopic (v.cast l r) := by
  subst s t
  exact e

theorem halves (p : Path x y) (m : p Bridge.half = z) :
    ∃ (l : Path x z) (r : Path y z), Pieces p l r := by
  let F := p.toContinuousMap
  let L := (seg 0 Bridge.half).map p.continuous
  let R := (seg 1 Bridge.half).map p.continuous
  let l := L.cast p.source.symm m.symm
  let r := R.cast p.target.symm m.symm
  refine ⟨l,r,fun _ => rfl,fun _ => rfl,?_⟩
  have eq : route (l.trans r.symm) = route p := by
    let f := (seg 0 Bridge.half).trans (seg 1 Bridge.half).symm
    letI : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0,⟨le_rfl,zero_le_one⟩⟩
    have H : f.Homotopic (seg 0 1) := SimplyConnectedSpace.paths_homotopic _ _
    have e : l.trans r.symm =
        (f.map p.continuous).cast p.source.symm p.target.symm := by
      unfold f
      rw [Path.map_trans,← Path.map_symm]
      rfl
    rw [e]
    have he : (Path.map (seg 0 1) p.continuous).cast p.source.symm p.target.symm = p := by
      ext t
      exact congrArg p (whole t)
    have hh := H.map F
    have e' := casting hh p.source.symm p.target.symm
    erw [he] at e'
    exact Quotient.sound e'
  exact eq.symm

theorem along_join (p : Route x y) (q : Route y z) (u : Pi1 z) :
    along (p ≫ q) u = along p (along q u) := by
  change (p ≫ q) ≫ (u : Route z z) ≫ Groupoid.inv (p ≫ q) =
    p ≫ (q ≫ (u : Route z z) ≫ Groupoid.inv q) ≫ Groupoid.inv p
  simp [Groupoid.inv_eq_inv]

end

variable (γ : Path (Fusion.start j) (Fusion.stop j))

def OnBand {Ω : Set E} {d : ℝ} (j : Fusion.Gap Ω d) (a : Cuff.Box Ω)
    (p : Path (Fusion.start j) (Fusion.stop j)) : Prop :=
  ∃ (f : ℝ → E) (u : ℝ), 0 < u ∧ Tubular.Spine Ω f ∧ Tubular.Carries a f u ∧
    (∀ s : I, f (Fusion.atMid j s) = (p s).val) ∧
    ContDiff ℝ ∞ (sheet f) ∧ (∀ z, LocalRead (sheet f) z) ∧
    (Topology.IsEmbedding fun z : rect u => sheet f z) ∧
    ∀ (t : I) (z : ℝ), |z| ≤ u → (sheet f (t,z) ∈ Ω ↔ Fusion.InteriorTime t)

theorem box_of_band {Ω : Set E} {d : ℝ} {j : Fusion.Gap Ω d}
    (hs : Fusion.Straight Ω) {p : Path (Fusion.start j) (Fusion.stop j)}
    (hg : Fusion.Attached j p) : ∃ a, OnBand j a p := by
  obtain ⟨f,g,F,w,rfl,hw,sf,lf,hi,_,hm,hp⟩ := hg
  obtain ⟨a,u,hu,le,ha⟩ := Tubular.install g hs hw
  refine ⟨a,f,u,hu,g,ha,fun s => ?_,sf,lf,embedding sf.continuous ?_,fun t z h =>
    hm t z (h.trans le)⟩
  · simpa only [sheet_zero] using hp s
  · have v : rect u ⊆ rect w :=
      Set.prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg le) le)
    exact fun x hx y hy e => congrArg Subtype.val
      (hi.injective (a₁:=⟨x,v hx⟩) (a₂:=⟨y,v hy⟩) e)

theorem midpoint (c : OnBand j a γ) : γ Bridge.half = a.centre := by
  obtain ⟨f,u,_,_,t,e,_⟩ := c
  apply Subtype.ext
  rw [←e]
  change f _ = a.q ((0,0),0)
  rw [t _ _ (by norm_num) (by norm_num),mul_zero,sheet_zero]
  congr 1
  change d+(1-2*d)*(1/2) = (0+1)/2
  ring
end BK.Geo.Split
