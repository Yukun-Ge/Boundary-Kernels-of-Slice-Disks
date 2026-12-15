import BoundaryKernels.BirthMove
import BoundaryKernels.BandMove
import BoundaryKernels.RegularLevels

/-! Exact complements of the zero sets. The sign formula for the incoming
and outgoing edges is also valid on and beyond the corners. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
lemma thin (x : ℝ) : Thin x ↔ x^2 < 1 := by
  constructor
  · rintro ⟨l,h⟩;nlinarith
  · intro v;constructor <;> nlinarith
lemma wide (x : ℝ) : Wide x ↔ 1 < x^2 := by
  constructor
  · rintro (l|h) <;> nlinarith
  · intro v;by_contra h
    unfold Wide at h;push_neg at h
    nlinarith [h.1,h.2]
lemma outside_iff (p : P) : Out (home p.1) ↔ 1 < X p ∨ 1 < Z p := by
  rw [X,Z,←wide,←wide]
  change (2+p.1.1.1 < 1 ∨ 3 < 2+p.1.1.1 ∨ p.1.2 < -1 ∨ 1 < p.1.2) ↔ _
  unfold Wide
  rw [or_assoc]
  exact or_congr (by constructor <;> intro h <;> linarith)
    (or_congr (by constructor <;> intro h <;> linarith) Iff.rfl)
lemma inside_iff (p : P) : In (home p.1) ↔ X p < 1 ∧ Z p < 1 := by
  rw [X,Z,←thin,←thin]
  change (1 < 2+p.1.1.1 ∧ 2+p.1.1.1 < 3 ∧ -1 < p.1.2 ∧ p.1.2 < 1) ↔ _
  rw [←and_assoc]
  exact and_congr (by unfold Thin;constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith) Iff.rfl

variable (c : Size) (w : Width)
lemma birth_ne (p : P) : birthSq c p ≠ 0 ↔ T p < 1/2 ∨ 1 < X p ∨ 1 < Z p ∨
    (1/2 < T p ∧ X p < 1 ∧ Z p < 1) := by
  constructor
  · intro e
    rcases lt_or_gt_of_ne e with k|k
    · have a := max_lt_iff.mp k
      obtain ⟨u,v⟩ := max_lt_iff.mp (sub_neg.mp a.1)
      have x : X p < 1 := lt_of_not_ge fun j =>
        not_lt.mpr ((lip_one c).symm.trans_le (lip_mono c j)) u
      have z : Z p < 1 := lt_of_not_ge fun j =>
        not_lt.mpr ((lip_one c).symm.trans_le (lip_mono c j)) v
      have t : 1/2 < T p := lt_of_not_ge fun j =>
        not_lt.mpr ((um j).trans_eq mid) (sub_neg.mp a.2)
      exact .inr (.inr (.inr ⟨t,x,z⟩))
    have e : ¬(X p ≤ 1 ∧ Z p ≤ 1 ∧ 1/2 ≤ T p) := by
      rintro ⟨x,z,t⟩
      have v := lip_mono c x
      have r := lip_mono c z
      have b := um t
      rw [lip_one] at v r
      rw [mid] at b
      exact not_lt.mpr (max_le (sub_nonpos.mpr (max_le v r)) (sub_nonpos.mpr b)) k
    push_neg at e
    by_cases l : 1 < X p
    · exact .inr (.inl l)
    by_cases j : 1 < Z p
    · exact .inr (.inr (.inl j))
    exact .inl (e (not_lt.mp l) (not_lt.mp j))
  · intro k h
    obtain ⟨x,z,t⟩ := bsn c p h.le
    rcases k with b|b|b|⟨l,r,j⟩
    · exact not_lt.mpr t b
    · exact not_lt.mpr x b
    · exact not_lt.mpr z b
    rcases bsp c p h.ge with f|f|f <;> linarith

variable {O : Set E} (h : Old O) (a : Box (space O))
lemma birth_flat (p : P) : localize p ∈ Split.ext h ↔
    home p.1 ∈ O ∧ ¬(Y p = 0 ∧ birthSq c p = 0) := by
  change (home p.1,p.2) ∈ Split.ext h ↔ _
  rw [formula,Clear,outside_iff,inside_iff,not_and_or,show (¬birthSq c p = 0) ↔ _ from birth_ne c p]
  change (home p.1 ∈ O ∧ (T p < 1/2 ∨ (Y p ≠ 0 ∨ 1 < X p ∨ 1 < Z p) ∨
    1/2 < T p ∧ X p < 1 ∧ Z p < 1)) ↔ _
  tauto

lemma ms (p : P) : miss p.1 ↔ Y p ≠ 0 ∨ 1 < X p := by rw [miss,wide];rfl

lemma band_flat (p : P) : atChart a.q p ∈ a.exterior ↔ ¬(Y p = 0 ∧ bandSq p = 0) := by
  change (a.q p.1 ∈ a.Z ∨ (T p < 1/2 ∧ a.q p.1 ∈ space O) ∨
    (1/2 < T p ∧ (a.q p.1 ∈ a.Z ∨ a.q p.1 ∈ a.q '' slab))) ↔ _
  rw [a.localZ,a.links,a.imageQ,ms,thin,wide]
  change ((Y p ≠ 0 ∨ 1 < X p) ∨ X p < 1 ∧ 1 < Z p) ∨
    T p < 1/2 ∧ ((Y p ≠ 0 ∨ 1 < X p) ∨ X p < 1) ∨
    1/2 < T p ∧ (((Y p ≠ 0 ∨ 1 < X p) ∨ X p < 1 ∧ 1 < Z p) ∨ Thin p.1.2) ↔ _
  rw [thin,show bandSq p = 0 ↔ _ from le_antisymm_iff,ssn,ssp]
  rw [show p.1.2^2 = Z p from rfl]
  simp only [not_and_or,not_or,not_le]
  tauto

include h in
lemma raise_old (p : P) : home (raise c w p).1 ∈ O ↔ home p.1 ∈ O := by
  by_cases b : Side (home p.1)
  · have m : Side (home (raise c w p).1) := by
      by_contra n
      have d : ¬Side (lift c w (localize p)).1 := by rw [lifted];exact n
      have j := (lift c w).injective (far c w _ d)
      rw [lifted] at j
      exact n (by rw [localize.injective j];exact b)
    exact iff_of_true (h.empty _ m) (h.empty _ b)
  have r := far c w (localize p) b
  rw [lifted] at r
  rw [localize.injective r]

def capOpen := carry (lift c w) (Split.ext h)
def neckOpen := carry (onBand w a) a.exterior

lemma birth_local (p : P) : localize p ∈ capOpen c w h ↔
    home p.1 ∈ O ∧ ¬(Y p = 0 ∧ birthRd c p = 0) := by
  obtain ⟨q,rfl⟩ := (raise c w).surjective p
  rw [capOpen,←lifted,carried,birth_flat c h,raise_old c w h]
  apply and_congr_right
  intro _
  apply not_congr
  apply and_congr_right
  intro hy
  have eq : Y q = 0 := hy
  have l : (dyn true w).weight q = 1 := (congrArg (weight w) eq).trans (weight₀ w)
  have e := zero_iff _ _ (birth_between c w) q l
  exact (zero_min.symm.trans e.symm).trans zero_min

lemma saddle_local (p : P) : atChart a.q p ∈ neckOpen w a ↔ ¬(Y p = 0 ∧ bandRd p = 0) := by
  obtain ⟨q,rfl⟩ := (turn w).surjective p
  rw [neckOpen,←local_move,carried,band_flat]
  apply not_congr
  apply and_congr_right
  intro hy
  have l : (dyn false w).weight q = 1 := (congrArg (weight w) hy).trans (weight₀ w)
  have e := zero_iff _ _ (fusion_between w) q l
  exact (zero_min.symm.trans e.symm).trans zero_min

lemma saddle_outside {r : E} (k : r ∉ range a.q) (t : I) :
    (r,t) ∈ neckOpen w a ↔ r ∈ space O := by
  rw [neckOpen,←external w a k t,carried]
  have j : r ∉ a.q '' tile := fun b => k (image_subset_range _ _ b)
  have l : r ∉ a.q '' slab := fun b => k (image_subset_range _ _ b)
  change ((r ∈ space O ∧ r ∉ a.q '' tile) ∨ Cut.low t ∧ r ∈ space O ∨
    Cut.high t ∧ ((r ∈ space O ∧ r ∉ a.q '' tile) ∨ r ∈ a.q '' slab)) ↔ _
  tauto

end BK.Geo.Round
