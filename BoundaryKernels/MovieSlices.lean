import BoundaryKernels.Physical

/-! Exact time slices of the realized double, with closed inequalities
on both sides of every gluing. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
namespace Stack
variable {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  {a : C(K,X)} {b : C(K,Y)} (d : Stack a b)
lemma early_iff {p : W} (v : p.2 ≤ d.s) : p ∈ range d.put ↔ p ∈ range d.l := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨q,rfl⟩ := d.left_slice _ v
    exact ⟨q,(d.pl q).symm⟩
  rintro ⟨q,rfl⟩;exact ⟨_,d.pl q⟩
lemma late_iff {p : W} (v : d.s+1 ≤ p.2) : p ∈ range d.put ↔ p ∈ range d.r := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨q,rfl⟩ := d.right_slice _ v
    exact ⟨q,(d.pr q).symm⟩
  rintro ⟨q,rfl⟩;exact ⟨_,d.pr q⟩
lemma gap_iff {p : W} (v : p.2 ∈ Icc d.s (d.s+1)) : p ∈ range d.put ↔ p.1 ∈ range d.j := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨q,t⟩,rfl⟩ := d.mid_slice _ v
    rw [pm]
    exact ⟨q,rfl⟩
  rintro ⟨x,e⟩
  let t : I := ⟨p.2-d.s,sub_nonneg.mpr v.1,by linarith [v.2]⟩
  refine ⟨Bridge.edge a b (x,t),?_⟩
  rw [pm]
  exact Prod.ext e (show d.s+(p.2-d.s) = p.2 by ring)
end Stack

variable (c : Size) (w : Width) {O : Set E} (h : Old O) (a : Box (space O))
abbrev screen := spaceTime c w h a
lemma half {p : W} (e : p.2 ≤ 3) : p ∈ screen c w h a ↔ p ∈ range (traceMap c w h a) :=
  (mirror c w h a).early_iff e
lemma symmetry {p : W} (e : p.2 ≤ 3) :
    reflect p ∈ screen c w h a ↔ p ∈ screen c w h a := by
  have k : (mirror c w h a).s+1 ≤ (reflect p).2 :=
    show 3+1 ≤ 7-p.2 by linarith
  rw [half c w h a e]
  refine ((mirror c w h a).late_iff k).trans ?_
  exact ⟨fun ⟨q,bq⟩ => ⟨q,reflect.injective bq⟩,fun ⟨q,bq⟩ => ⟨q,congrArg reflect bq⟩⟩

lemma whole_time {p : W} (e : p ∈ screen c w h a) : p.2 ∈ Icc (0:ℝ) 7 := by
  obtain ⟨z,rfl⟩ := e
  refine Bridge.casesJ (upper h a) (upper h a)
    (P:=fun y => (movie c w h a y).2 ∈ Icc (0:ℝ) 7) ?_ ?_ ?_ z
  · intro x
    rw [Stack.pl]
    change (traceMap c w h a x).2 ∈ Icc (0:ℝ) 7
    obtain ⟨l,r⟩ := duration c w h a x
    constructor <;> linarith
  · intro x
    rw [Stack.pr]
    change 7-(traceMap c w h a x).2 ∈ Icc (0:ℝ) 7
    obtain ⟨l,r⟩ := duration c w h a x
    constructor <;> linarith
  intro x t
  rw [Stack.pm]
  change 3+(t:ℝ) ∈ Icc (0:ℝ) 7
  constructor <;> linarith [t.2.1,t.2.2]
lemma slice₁ (r : E) (t : I) : (r,(t:ℝ)) ∈ screen c w h a ↔ (r,t) ∈ capOpen c w h := by
  rw [half c w h a (show (t:ℝ) ≤ 3 by linarith [t.2.2])]
  refine ((run c w h a).early_iff (p:=(r,(t:ℝ))) t.2.2).trans ?_
  have k := range_piece (lift c w) (Split.ext h) 0 (r,t)
  rw [show stamp 0 (r,t) = (r,(t:ℝ)) by simp [stamp]] at k
  exact k
lemma slice₂ (r : E) {s : ℝ} (v : s ∈ Icc (1:ℝ) 2) :
    (r,s) ∈ screen c w h a ↔ r ∈ range (bridgeMark c w (O:=O)) := by
  rw [half c w h a (show s ≤ 3 by linarith [v.2])]
  exact (run c w h a).gap_iff (p:=(r,s)) ⟨v.1,show s ≤ 1+1 by linarith [v.2]⟩
lemma slice₃ (r : E) (t : I) :
    (r,2+(t:ℝ)) ∈ screen c w h a ↔ (r,t) ∈ saddleOpen c w a := by
  rw [half c w h a (show 2+(t:ℝ) ≤ 3 by linarith [t.2.2])]
  exact ((run c w h a).late_iff (p:=(r,2+(t:ℝ)))
    (show 1+1 ≤ 2+(t:ℝ) by linarith [t.2.1])).trans (range_piece _ _ _ (r,t))
lemma slice₄ (r : E) {s : ℝ} (v : s ∈ Icc (3:ℝ) 4) :
    (r,s) ∈ screen c w h a ↔ r ∈ range (finishMark c w a) :=
  (mirror c w h a).gap_iff (p:=(r,s)) ⟨v.1,show s ≤ 3+1 by linarith [v.2]⟩

lemma free_slice (r : E) : (r,0) ∈ screen c w h a ↔ r ∈ O :=
  (slice₁ c w h a r 0).trans (bottom c w h r)
lemma cap_slice (r : E) : (r,7) ∈ screen c w h a ↔ r ∈ O := by
  have v := symmetry c w h a (p:=(r,0)) (by norm_num)
  rw [show reflect (r,0) = (r,7) by simp [reflect]] at v
  exact v.trans (free_slice c w h a r)

lemma collar₀ (r : E) {t : I} (v : (t:ℝ) ≤ 1/4) : (r,(t:ℝ)) ∈ screen c w h a ↔ r ∈ O :=
  (slice₁ c w h a r t).trans ((birth_constant c w h r
    ((flat₀ v).trans (flat₀ (show ((0:I):ℝ) ≤ 1/4 by norm_num)).symm)).trans (bottom c w h r))
lemma collar₁ (r : E) {t : I} (v : 3/4 ≤ (t:ℝ)) :
    (r,(t:ℝ)) ∈ screen c w h a ↔ r ∈ range (bridgeMark c w (O:=O)) :=
  (slice₁ c w h a r t).trans ((birth_constant c w h r
    ((flat₁ v).trans (flat₁ (show 3/4 ≤ ((1:I):ℝ) by norm_num)).symm)).trans
    ((slice₁ c w h a r 1).symm.trans (slice₂ c w h a r (s:=1) (by norm_num))))
lemma collar₂ (r : E) {t : I} (v : (t:ℝ) ≤ 1/4) :
    (r,2+(t:ℝ)) ∈ screen c w h a ↔ r ∈ range (bridgeMark c w (O:=O)) := by
  have m := (slice₃ c w h a r t).trans ((neck_constant c w a r
    ((flat₀ v).trans (flat₀ (show ((0:I):ℝ) ≤ 1/4 by norm_num)).symm)).trans
    (slice₃ c w h a r 0).symm)
  exact m.trans (slice₂ c w h a r (s:=2+((0:I):ℝ)) (by norm_num))
lemma collar₃ (r : E) {t : I} (v : 3/4 ≤ (t:ℝ)) :
    (r,2+(t:ℝ)) ∈ screen c w h a ↔ r ∈ range (finishMark c w a) := by
  have m := (slice₃ c w h a r t).trans ((neck_constant c w a r
    ((flat₁ v).trans (flat₁ (show 3/4 ≤ ((1:I):ℝ) by norm_num)).symm)).trans
    (slice₃ c w h a r 1).symm)
  exact m.trans (slice₄ c w h a r (s:=2+((1:I):ℝ)) (by norm_num))
end BK.Geo.Round
