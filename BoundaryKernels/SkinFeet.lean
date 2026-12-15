import BoundaryKernels.SkinShrink
import BoundaryKernels.BoundaryTheorem

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
abbrev Knot (O : Set E) := ↥(Oᶜ)
def point (x z : ℝ) : E := ((x,0),z)
def panel (x : D) : E := point (2+x.1) x.2
lemma panel_i : Injective panel := by
  intro x y e
  have h : 2+x.1 = 2+y.1 := congrArg (fun p : E => p.1.1) e
  have k : x.2 = y.2 := congrArg (fun r : E => r.2) e
  exact Prod.ext (by linarith) k
lemma rim_x (r : Rim) : |r.val.1| ≤ 1 ∧ |r.val.2| ≤ 1 := by
  rw [←max_le_iff,←square,unit]
lemma panel_middle (x : D) : In (panel x) ↔ ‖x‖ < 1 := by
  rw [square,max_lt_iff,abs_lt,abs_lt]
  change (1 < 2+x.1 ∧ 2+x.1 < 3 ∧ -1 < x.2 ∧ x.2 < 1) ↔ _
  constructor
  · rintro ⟨a,b,c,d⟩;exact ⟨⟨by linarith,by linarith⟩,c,d⟩
  rintro ⟨⟨a,b⟩,c,d⟩;exact ⟨by linarith,by linarith,c,d⟩
lemma panel_clear (x : D) : Clear (panel x) ↔ 1 < ‖x‖ := by
  rw [square,lt_max_iff,lt_abs,lt_abs]
  change (0 ≠ (0:ℝ) ∨ 2+x.1 < 1 ∨ 3 < 2+x.1 ∨ x.2 < -1 ∨ 1 < x.2) ↔ _
  constructor
  · rintro (a|a|a|a|a)
    · exact (a rfl).elim
    · exact .inl (.inr (by linarith))
    · exact .inl (.inl (by linarith))
    · exact .inr (.inr (by linarith))
    exact .inr (.inl a)
  rintro ((a|a)|a|a)
  · exact .inr (.inr (.inl (by linarith)))
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inr (.inr a)))
  exact .inr (.inr (.inr (.inl (by linarith))))

variable {O : Set E} (h : Old O)
lemma rim_off (r : Rim) : panel r.val ∉ space O := by
  rintro ⟨_,k⟩
  rw [panel_clear,panel_middle,unit] at k
  exact k.elim (lt_irrefl _) (lt_irrefl _)
include h in
lemma panel_free (r : D) (e : ‖r‖ ≤ 1) : panel r ∈ O := by
  rw [square,max_le_iff,abs_le] at e
  exact h.empty _ (show (1:ℝ)/2 < 2+r.1 by linarith [e.1.1])
lemma old_off (x : Knot O) : x.val ∉ space O := fun k => x.property k.1

variable (a : Cuff.Box (space O))
def tip (s : ℝ) (z : J) := a.q (point s z.val)
def wing (z : J) (t : I) := a.q (point (2*(t:ℝ)-1) z.val)
lemma tip₀ (z : J) : wing a z 0 = tip a (-1) z := by norm_num [wing,tip]
lemma tip₁ (z : J) : wing a z 1 = tip a 1 z := by norm_num [wing,tip]
lemma wing_i {z y : J} {t v : I} (k : wing a z t = wing a y v) : z = y ∧ t = v := by
  have j := a.emb.injective k
  have u : 2*(t:ℝ)-1 = 2*(v:ℝ)-1 := congrArg (fun p : E => p.1.1) j
  have g : z.val = y.val := congrArg Prod.snd j
  exact ⟨Subtype.ext g,Subtype.ext (by linarith)⟩

lemma long_edge (z : J) (t : I) : wing a z t ∉ a.B ↔ |z.val| = 1 := by
  rw [wing,a.localB]
  have k : ¬ Cuff.miss (point (2*(t:ℝ)-1) z.val) := by
    change ¬(0 ≠ (0:ℝ) ∨ 2*(t:ℝ)-1 < -1 ∨ 1 < 2*(t:ℝ)-1)
    rintro (i|i|i)
    · exact i rfl
    all_goals linarith [t.2.1,t.2.2]
  have d : ¬Cuff.Wide z.val := not_or.mpr ⟨not_lt.mpr z.2.1,not_lt.mpr z.2.2⟩
  change ¬(_ ∨ Cuff.Thin (2*(t:ℝ)-1) ∧ Cuff.Wide z.val ∨ Cuff.Thin z.val) ↔ _
  rw [or_iff_right k,show Cuff.Thin (2*(t:ℝ)-1) ∧ Cuff.Wide z.val ↔ False from iff_false_intro (fun w => d w.2),
    false_or,show Cuff.Thin z.val ↔ |z.val| < 1 from abs_lt.symm]
  exact ⟨fun m => (jb z).antisymm (not_lt.mp m),fun k => not_lt.mpr k.ge⟩

lemma ends_only (z : J) (t : I) (k : wing a z t ∉ space O) : t = 0 ∨ t = 1 := by
  by_cases e : t = 0
  · exact .inl e
  by_cases f : t = 1
  · exact .inr f
  have w : (t:ℝ) ≠ 0 := fun v => e (Subtype.ext v)
  have y : (t:ℝ) ≠ 1 := fun v => f (Subtype.ext v)
  exact (k ((a.links _).mpr (.inr (show -1 < 2*(t:ℝ)-1 ∧ 2*(t:ℝ)-1 < 1 from
    ⟨by linarith [lt_of_le_of_ne t.2.1 (Ne.symm w)],by linarith [lt_of_le_of_ne t.2.2 y]⟩)))).elim

structure Feet where
  u : ℝ
  pos : 0 < u
  le : u ≤ 1
  old : ∀ z, tip a (-1) z = point 0 (u*z.val)
  fresh : ∀ z, tip a 1 z = point 1 (u*z.val)
  onOld : ∀ z, tip a (-1) z ∉ O

include h in
lemma feet {d : ℝ} {j : Fusion.Gap (space O) d} {p : Path (Fusion.start j) (Fusion.stop j)}
    (k : OnBand j a p) : Nonempty (Feet a) := by
  obtain ⟨f,u,hu,s,c,_⟩ := k
  have l : ∀ z, tip a (-1) z = point 0 (u*z.val) := by
    intro z
    unfold tip point
    rw [c _ _ (by norm_num) z.property]
    norm_num [sheet,s.left,Fusion.line]
  have r : ∀ z, tip a 1 z = point 1 (u*z.val) := by
    intro z
    unfold tip point
    rw [c _ _ (by norm_num) z.property]
    norm_num [sheet,s.right,Fusion.line]
  have w (b : ℝ) (e : b = -1 ∨ b = 1) (z : J) : tip a b z ∉ space O := by
    rw [tip,a.links]
    rcases e with rfl|rfl <;> norm_num [point,Cuff.miss,Cuff.Wide,Cuff.Thin]
  refine ⟨⟨u,hu,?_,l,r,?_⟩⟩
  · let z : J := ⟨1,by norm_num⟩
    have q := w 1 (.inr rfl) z
    rw [r,show u*z.val = u from mul_one _] at q
    exact le_of_not_gt fun v => q ⟨h.empty _ (show (1:ℝ)/2 < 1 by norm_num),
      .inl (.inr (.inr (.inr (.inr v))))⟩
  intro z g
  apply w (-1) (.inl rfl) z
  refine ⟨g,.inl (.inr (.inl ?_))⟩
  rw [l];exact zero_lt_one

end BK.Geo.Skin
