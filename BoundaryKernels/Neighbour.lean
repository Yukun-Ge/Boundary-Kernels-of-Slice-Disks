import BoundaryKernels.Tubular
import Mathlib.Topology.MetricSpace.Thickening

/-! An open local coordinate map on a uniform tube. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Topology unitInterval
namespace BK.Geo.Tubular
open Arc

variable {Ω : Set E} {f : ℝ → E} (g : Spine Ω f) (h : Fusion.Straight Ω)

def boxGood (Ω : Set E) (f : ℝ → E) (p : E × E) : Prop :=
  (coord f p.1 ∈ Ω ↔ legal p.1) ∧
  map (coord f) (𝓝 p.1) = 𝓝 (coord f p.1) ∧
  (coord f p.1 = coord f p.2 → p.1 = p.2)

include g h
theorem inner : axisSet ×ˢ axisSet ⊆ interior {p | boxGood Ω f p} := by
  rintro ⟨p,q⟩ ⟨⟨s,hs,rfl⟩,⟨t,_,rfl⟩⟩
  let a := (Fusion.line s,Fusion.line t)
  rw [mem_interior_iff_mem_nhds]
  have m : ∀ᶠ p in 𝓝 a, coord f p.1 ∈ Ω ↔ legal p.1 :=
    (continuous_fst.continuousAt (x:=a)).eventually (chartAt g h s hs)
  obtain ⟨U,u,hi,he⟩ := good g.smooth s (g.tangent s)
  have v : ∀ᶠ p in 𝓝 a, p.1 ∈ U := continuous_fst.continuousAt u
  change ∀ᶠ p in 𝓝 a, boxGood Ω f p
  by_cases e : s = t
  · have w : ∀ᶠ p in 𝓝 a, p.2 ∈ U :=
      continuous_snd.continuousAt (show U ∈ 𝓝 (Fusion.line t) by rwa [←e])
    filter_upwards [m,v,w] with p hp h1 h2
    exact ⟨hp,he _ h1,fun eq => hi h1 h2 eq⟩
  have c := (smooth g.smooth).continuous
  have ne : coord f (Fusion.line s) ≠ coord f (Fusion.line t) := by
    rw [zero,zero]
    exact g.inj.ne e
  have w : ∀ᶠ p in 𝓝 a, coord f p.1 ≠ coord f p.2 :=
    (isOpen_ne_fun (c.comp continuous_fst) (c.comp continuous_snd)).mem_nhds ne
  filter_upwards [m,v,w] with p hp h1 h2
  exact ⟨hp,he _ h1,fun e => (h2 e).elim⟩

theorem tube :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Metric.thickening ε axisSet,
      ∀ q ∈ Metric.thickening ε axisSet, boxGood Ω f (p,q) := by
  obtain ⟨U,V,hu,hv,u,v,w⟩ := generalized_tube_lemma compact compact isOpen_interior (inner g h)
  obtain ⟨ε,he,e⟩ := compact.exists_thickening_subset_open (hu.inter hv) (subset_inter u v)
  refine ⟨ε,he,fun p hp q hq => ?_⟩
  have H : (p,q) ∈ interior {y | boxGood Ω f y} := w ⟨(e hp).1,(e hq).2⟩
  exact (show (p,q) ∈ {y | boxGood Ω f y} from interior_subset H)

end BK.Geo.Tubular
