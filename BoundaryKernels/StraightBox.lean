import BoundaryKernels.SmoothBox
import BoundaryKernels.ChartRays
import BoundaryKernels.Geometric

/-! A single prescribed word, a single band chart, and control
of that very chart all the way past both end faces. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Tubular
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))

def R (d : ℝ) := 1-2*d
def Controlled (d : ℝ) (a : Cuff.Box (space O)) :=
  SmoothBox a ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ d ∧ ∀ x y : ℝ, x ≤ -R d ∨ R d ≤ x →
    a.q ((x,y),0) = ((stretch ρ x,reduce ρ y),0)

include j in
lemma interval : 0 < R d ∧ R d < 1 := ⟨Fusion.dpos j,by unfold R;linarith [j.pos]⟩

include j in
lemma control {f : ℝ → E} (g : Spine (space O) f) (flat : Fusion.Flat d f)
    {ρ : ℝ} (hr : 0 < ρ) (rd : ρ ≤ d) (q : a.q = coord f ∘ fit ρ) :
    Controlled d a := by
  refine ⟨smooth_tile a g hr q,ρ,hr,rd,fun x y hx => ?_⟩
  have wing : stretch ρ x ≤ d ∨ 1-d ≤ stretch ρ x := by
    unfold stretch
    obtain ⟨l,u⟩ := interval j
    rcases hx with w|w
    · have t := (increasing hr).monotone w
      rw [fixed (show -R d ∈ Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)] at t
      left;unfold R at t;linarith
    · have t := (increasing hr).monotone w
      rw [fixed (show R d ∈ Icc (-1:ℝ) 1 from ⟨by linarith,u.le⟩)] at t
      right;unfold R at t;linarith
  rw [q]
  change coord f ((stretch ρ x,reduce ρ y),reduce ρ 0) = _
  simp only [coord,flat _ wing,flat.speed g.smooth _ wing]
  ext <;> simp [turn,Fusion.line,axis,reduce,tz]

lemma box_controlled (hs : Fusion.Straight (space O))
    {p : Path (Fusion.start j) (Fusion.stop j)} (hg : Fusion.FixedStrip j p) :
    ∃ a, OnBand j a p ∧ Controlled d a := by
  obtain ⟨f,g,flat,F,w,rfl,hw,sf,lf,hi,_,hm,hp⟩ := hg
  obtain ⟨a,ρ,hr,le,q,ha⟩ := install_controlled g hs (lt_min hw j.pos)
  have le' : ρ/3 ≤ w := by linarith [le.trans (min_le_left w d)]
  refine ⟨a,⟨f,ρ/3,by positivity,g,ha,fun s => ?_,sf,lf,embedding sf.continuous ?_,
    fun t z h => hm t z (h.trans le')⟩,control j a g flat hr (le.trans (min_le_right ..)) q⟩
  · simpa only [sheet_zero] using hp s
  · have v : rect (ρ/3) ⊆ rect w :=
      Set.prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg le') le')
    exact fun x hx y hy e => congrArg Subtype.val
      (hi.injective (a₁:=⟨x,v hx⟩) (a₂:=⟨y,v hy⟩) e)

theorem controlled_draw (h : Old O) (A : Path (o h j) (far j))
    (w : Attach.Pre (Pi1 (o h j))) :
    ∃ a γ l r, Drawn h j a A γ l r w ∧ Controlled d a := by
  obtain ⟨q,hq⟩ := prescribe (rail h j) (A.map (inc (U O)).continuous) (identify h j w)
  obtain ⟨p,he,hg⟩ := Fusion.realize_flat (straight h) j q.symm
  obtain ⟨b,hb,H⟩ := box_controlled j (straight h) hg
  obtain ⟨u,v,t⟩ := halves p (midpoint j b p hb)
  have e : route p.symm = route q := by
    rw [route_symm,←show route q.symm = route p from Quotient.sound he,route_symm]
    simp
  refine ⟨b,p,u,v,⟨hb,t,Eq.trans ?_ hq⟩,H⟩
  unfold bandClass strand loop
  rw [route_trans,route_trans,e]
  rfl

lemma core {γ : Path (Fusion.start j) (Fusion.stop j)} (c : OnBand j a γ)
    {x : space O} {l : Path x a.centre} (hl : ∀ t, ∃ u, l t = γ u) (i : Bool) :
    Within a i l := by
  obtain ⟨f,u,_,_,t,e,_⟩ := c
  intro v
  obtain ⟨k,hk⟩ := hl v
  let z := 2*Fusion.mid d k-1
  have b : Cuff.Thin z := by
    obtain ⟨l,r⟩ := Fusion.mid_mem j k
    unfold z Cuff.Thin
    constructor <;> linarith [j.pos]
  refine ⟨((z,0),0),⟨by simp,Or.inr b⟩,?_⟩
  rw [hk,←e,t _ _ ⟨b.1.le,b.2.le⟩ (by norm_num),mul_zero,sheet_zero]
  congr 1
  change (2*Fusion.mid d k-1+1)/2 = Fusion.mid d k
  ring

end BK.Geo.Split.Ends
