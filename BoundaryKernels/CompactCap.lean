import BoundaryKernels.CompactPieces

/-! Compactness for the full removed set in the explicit model. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split
variable {O : Set E} (h : Old O) (m : Design O) (D : Cap O)
local notation "M₇" => screen m.c m.w h m.a

lemma compact_forward (k : IsCompact Oᶜ) : IsCompact (window M₇ 0 3) := by
  have f := cap_compact h m.c m.w k
  have v := cut_compact m.a m.c m.w k
  have l : IsCompact (window M₇ 0 1) := by
    have u := part (S:=M₇) f 0 (by intro x t;rw [zero_add];exact slice₁ _ _ _ _ _ _)
    simpa only [zero_add] using u
  have b : IsCompact (range (bridgeMark m.c m.w (O:=O)))ᶜ := by
    apply compact_end f
    intro r
    exact (slice₁ m.c m.w h m.a r 1).symm.trans (slice₂ m.c m.w h m.a r (s:=1) (by norm_num))
  have j : IsCompact (window M₇ 1 2) :=
    constant_part b fun x _ y => slice₂ _ _ _ _ x y
  have r : IsCompact (window M₇ 2 3) := by
    have u := part (S:=M₇) v 2 (slice₃ m.c m.w h m.a)
    norm_num at u;exact u
  exact append (append l j (by norm_num) (by norm_num)) r (by norm_num) (by norm_num)

lemma compact_double (k : IsCompact Oᶜ) : IsCompact (window M₇ 0 7) := by
  have f := compact_forward h m k
  have v := cut_compact m.a m.c m.w k
  have b : IsCompact (range (finishMark m.c m.w m.a))ᶜ := by
    apply compact_end v
    intro r
    exact (slice₃ m.c m.w h m.a r 1).symm.trans (slice₄ m.c m.w h m.a r
      (s:=2+((1:I):ℝ)) (by norm_num))
  have j : IsCompact (window M₇ 3 4) := constant_part b fun x _ y => slice₄ _ _ _ _ x y
  have r : window M₇ 4 7 = reflect '' window M₇ 0 3 := by
    ext p
    constructor
    · rintro ⟨⟨l,u⟩,n⟩
      have q : (reflect p).2 ∈ Icc (0:ℝ) 3 := by
        change 7-p.2 ∈ Icc (0:ℝ) 3
        constructor <;> linarith
      have v := symmetry m.c m.w h m.a (p:=reflect p) q.2
      have e : reflect (reflect p) = p := reflect.symm_apply_apply p
      rw [e] at v
      exact ⟨reflect p,⟨q,fun y => n (v.mpr y)⟩,e⟩
    rintro ⟨p,⟨⟨l,u⟩,n⟩,rfl⟩
    refine ⟨?_,fun y => n ((symmetry _ _ _ _ u).mp y)⟩
    change 7-p.2 ∈ Icc (4:ℝ) 7
    constructor <;> linarith
  exact append (append f j (by norm_num) (by norm_num))
    (r.symm ▸ f.image reflect.continuous) (by norm_num) (by norm_num)

def up (p : W) : W := (p.1,p.2+8)
lemma decomposition (oldO : Old O) :
    removed m.c m.a D =
      (window (exterior m.c m.w oldO m.a D) 0 8) ∪
      up '' (D.core ∩ {p : W | 0 ≤ p.2}) := by
  let B := exterior m.c m.w oldO m.a D
  have g (x : E) (t : ℝ) : (x,t) ∈ removed m.c m.a D ↔ 0 ≤ t ∧ (x,t) ∉ B := by
    have j : B = body m D := exact_complement _ _ _ _ oldO m.quiet
    rw [j]
    have n : (x,t) ∈ removed m.c m.a D → 0 ≤ t := fun v => v.1
    change _ ↔ 0 ≤ t ∧ ¬(0 ≤ t ∧ (x,t) ∉ removed m.c m.a D)
    tauto
  ext ⟨x,t⟩
  rw [g,mem_union]
  constructor
  · rintro ⟨l,n⟩
    rcases le_total t 8 with b|b
    · exact .inl ⟨⟨l,b⟩,n⟩
    have o : (x,t-8) ∈ D.core :=
      Classical.byContradiction fun k => n ((after_cap m.c m.w oldO m.a D x b).mpr k)
    exact .inr ⟨(x,t-8),⟨o,sub_nonneg.mpr b⟩,by simp [up]⟩
  rintro (⟨l,n⟩|⟨p,⟨k,b⟩,e⟩)
  · exact ⟨l.1,n⟩
  have e1 : p.1 = x := congrArg Prod.fst e
  have e2 : p.2+8 = t := congrArg Prod.snd e
  change 0 ≤ p.2 at b
  have ep : (x,t-8) = p := Prod.ext e1.symm (by dsimp;linarith)
  refine ⟨by linarith,fun r => ?_⟩
  have f := (after_cap m.c m.w oldO m.a D x (t:=t) (by linarith)).mp r
  exact f (ep.symm ▸ k)

include h in
theorem compact (k : IsCompact D.core) : IsCompact (removed m.c m.a D) := by
  have f := compact_bottom D k
  have t : window (exterior m.c m.w h m.a D) 0 7 = window M₇ 0 7 := by
    ext p
    exact and_congr_right fun b => not_congr (before_cap _ _ _ _ _ b.2)
  have n := compact_double h m f
  rw [←t] at n
  have b : IsCompact (window (exterior m.c m.w h m.a D) 7 8) :=
    constant_part f (fun x _ e => cap_join _ _ _ _ _ x e)
  rw [decomposition m D h]
  exact (append n b (by norm_num) (by norm_num)).union
    ((k.inter_right (isClosed_le continuous_const continuous_snd)).image (by unfold up;fun_prop))

end BK.Geo.Round
