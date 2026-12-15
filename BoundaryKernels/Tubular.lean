import BoundaryKernels.NormalField

/-! A uniform neighbourhood of the whole compact core. Only the two
vertical coordinate lines through its endpoints meet the deleted set. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Topology unitInterval
namespace BK.Geo.Tubular
open Arc

def legal (p : E) := p.1.2 ≠ 0 ∨ (p.1.1 ≠ 0 ∧ p.1.1 ≠ 1)
def axisSet := Fusion.line '' Icc (0:ℝ) 1
theorem compact : IsCompact axisSet := isCompact_Icc.image Fusion.sl.continuous

variable {Ω : Set E} {f : ℝ → E} (g : Spine Ω f) (h : Fusion.Straight Ω)
include g
theorem endAt {t : ℝ} (ht : f t = Fusion.line t)
    (hn : ∀ᶠ x in 𝓝 (Fusion.line t), x ∈ Ω ↔ x.1 ≠ (Fusion.line t).1) :
    ∀ᶠ p in 𝓝 (Fusion.line t), coord f p ∈ Ω ↔ p.1 ≠ (t,0) := by
  obtain ⟨U,u,hi,_⟩ := good g.smooth t (g.tangent t)
  have e : coord f (Fusion.line t) = Fusion.line t := (zero f t).trans ht
  let k (p : E) : E := ((t,0),(coord f p).2)
  have v : k (Fusion.line t) = Fusion.line t := by unfold k;rw [e];rfl
  have c := (smooth g.smooth).continuous
  have a : ∀ᶠ p in 𝓝 (Fusion.line t), k p ∈ U :=
    (show Continuous k from continuous_const.prodMk c.snd).continuousAt (by rw [v];exact u)
  have b : ∀ᶠ p in 𝓝 (Fusion.line t), coord f p ∈ Ω ↔ (coord f p).1 ≠ (t,0) :=
    c.continuousAt (by rw [e];exact hn)
  filter_upwards [u,a,b] with p hp hk hb
  rw [hb,ne_eq,ne_eq,not_iff_not]
  have ke : coord f (k p) = k p := by
    unfold k
    rw [atSheet]
    simp [sheet,ht,Fusion.line]
  constructor
  · intro he
    exact congrArg Prod.fst (hi hp hk (by rw [ke];exact Prod.ext he rfl))
  · intro he
    have hh : coord f p = coord f ((t,0),p.2) := congrArg _ (Prod.ext he rfl)
    rw [hh,atSheet]
    simp [sheet,ht,Fusion.line]

include h in
theorem chartAt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ p in 𝓝 (Fusion.line t), coord f p ∈ Ω ↔ legal p := by
  by_cases l : t = 0
  · subst t
    have n : ∀ᶠ p : E in 𝓝 (Fusion.line 0), p.1.1 ≠ 1 :=
      (isOpen_ne_fun continuous_fst.fst continuous_const).mem_nhds zero_ne_one
    filter_upwards [endAt g g.left h.left,n] with p a b
    rw [a,legal,ne_eq,Prod.ext_iff]
    simp [b,not_and_or,or_comm]
    tauto
  by_cases r : t = 1
  · subst t
    have n : ∀ᶠ p : E in 𝓝 (Fusion.line 1), p.1.1 ≠ 0 :=
      (isOpen_ne_fun continuous_fst.fst continuous_const).mem_nhds one_ne_zero
    filter_upwards [endAt g g.right h.right,n] with p a b
    rw [a,legal,ne_eq,Prod.ext_iff]
    simp [b,not_and_or,or_comm]
    tauto
  have n : ∀ᶠ p : E in 𝓝 (Fusion.line t), p.1.1 ≠ 0 ∧ p.1.1 ≠ 1 :=
    ((isOpen_ne_fun continuous_fst.fst continuous_const).inter
      (isOpen_ne_fun continuous_fst.fst continuous_const)).mem_nhds ⟨l,r⟩
  have v : ∀ᶠ p in 𝓝 (Fusion.line t), coord f p ∈ Ω :=
    (smooth g.smooth).continuous.continuousAt (h.interior.mem_nhds (by
      rw [zero];exact g.mid _ (lt_of_le_of_ne ht.1 (Ne.symm l)) (lt_of_le_of_ne ht.2 r)))
  filter_upwards [n,v] with p a b
  exact iff_of_true b (Or.inr a)
end BK.Geo.Tubular
