import BoundaryKernels.CornerGap
import BoundaryKernels.Quadratic

/-! Retain the width bound from the chart construction to separate the
band from the corners. All word and marking requirements still refer to
this very chart. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Tubular
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d)

lemma separated_box (hs : Fusion.Straight (space O))
    {p : Path (Fusion.start j) (Fusion.stop j)} (hg : Fusion.FixedStrip j p) :
    ∃ a, OnBand j a p ∧ Controlled d a ∧ Round.Away a := by
  obtain ⟨f,g,flat,F,w,rfl,hw,sf,lf,hi,_,hm,hp⟩ := hg
  obtain ⟨a,ρ,hr,le,q,ha⟩ := install_controlled g hs (lt_min hw j.pos)
  have le' : ρ/3 ≤ w := by linarith [le.trans (min_le_left w d)]
  refine ⟨a,⟨f,ρ/3,by positivity,g,ha,fun s => ?_,sf,lf,embedding sf.continuous ?_,
    fun t z h => hm t z (h.trans le')⟩,control j a g flat hr (le.trans (min_le_right ..)) q,Round.away a (by positivity : 0 < ρ/3)
      (by linarith [le.trans (min_le_right w d),j.small]) g ha⟩
  · simpa only [sheet_zero] using hp s
  · have v : rect (ρ/3) ⊆ rect w :=
      Set.prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg le') le')
    exact fun x hx y hy e => congrArg Subtype.val
      (hi.injective (a₁:=⟨x,v hx⟩) (a₂:=⟨y,v hy⟩) e)

theorem separated_draw (h : Old O) (A : Path (o h j) (far j))
    (w : Attach.Pre (Pi1 (o h j))) :
    ∃ a γ l r, Drawn h j a A γ l r w ∧ Controlled d a ∧ Round.Away a := by
  obtain ⟨q,hq⟩ := prescribe (rail h j) (A.map (inc (U O)).continuous) (identify h j w)
  obtain ⟨p,he,hg⟩ := Fusion.realize_flat (straight h) j q.symm
  obtain ⟨b,hb,H⟩ := separated_box j (straight h) hg
  obtain ⟨u,v,t⟩ := halves p (midpoint j b p hb)
  have e : route p.symm = route q := by
    rw [route_symm,←show route q.symm = route p from Quotient.sound he,route_symm]
    simp
  refine ⟨b,p,u,v,⟨hb,t,Eq.trans ?_ hq⟩,H⟩
  unfold bandClass strand loop
  rw [route_trans,route_trans,e]
  rfl

end BK.Geo.Split.Ends

namespace BK.Geo.Split
open Grid Arc Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
  (b : Room O d) (A : Path (o h j) (far j))
variable [PathConnectedSpace O]

theorem separated_word (w : Attach.Pre (Pi1 (anchorOld h j))) :
    ∃ a c v, Round.Quiet a c v ∧ ∀ {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
      (k : C(↥O,Z)), GraphModel h j b A k w a := by
  obtain ⟨a,γ,l,r,t,S,n⟩ := separated_draw j h A (backWord h j w)
  have m := both_ends h j b A t.1 t.2.1 S
  obtain ⟨c,v,V⟩ := Round.avoid a n
  letI := pc_new h j
  refine ⟨a,c,v,V,fun {_} _ _ k => ?_⟩
  have H := fixed_ends h j a A γ l r _ k t m
  exact Realized.graph h j b A k ⟨⟨⟨γ,l,r,t,m⟩,S.1,a.handle.2.2.1,upper_onto h j a,H⟩,
    rewrite_same (unslit_rel h j b A k w) H⟩

end BK.Geo.Split
