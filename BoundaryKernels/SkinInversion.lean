import BoundaryKernels.SkinTheorem

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball

def south : W := (0,-1)
def Q (p : W) : ℝ := p.1.1.1^2+p.1.1.2^2+p.1.2^2+p.2^2
def den (p : W) := Q (p-south)
def turn (p : W) : W := (2/den p) • (p-south) + south
lemma d_eq (p : W) : den p = p.1.1.1^2+p.1.1.2^2+p.1.2^2+(p.2+1)^2 := by
  simp [den,Q,south]
lemma positive {p : W} (n : p ≠ south) : 0 < den p := by
  rw [d_eq]
  by_contra! h
  have a := sq_nonneg p.1.1.1
  have b := sq_nonneg p.1.1.2
  have c := sq_nonneg p.1.2
  have d := sq_nonneg (p.2+1)
  exact n (Prod.ext (Prod.ext (Prod.ext
    (show p.1.1.1 = 0 by nlinarith) (show p.1.1.2 = 0 by nlinarith))
    (show p.1.2 = 0 by nlinarith)) (show p.2 = -1 by nlinarith))
lemma above {p : W} (a : 0 ≤ p.2) : p ≠ south := by
  rintro rfl
  norm_num [south] at a
lemma hom (c : ℝ) (p : W) : Q (c • p) = c^2 * Q p := by
  simp only [Q,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
lemma d_turn {p : W} (n : p ≠ south) : den (turn p) = 4/den p := by
  change Q (turn p-south) = _
  rw [turn,add_sub_cancel_right,hom,←den]
  have h := (positive n).ne'
  field_simp
  ring
lemma avoids {p : W} (n : p ≠ south) : turn p ≠ south := by
  have h := (d_turn n).symm ▸ (div_pos (by norm_num : (0:ℝ)<4) (positive n))
  intro k
  rw [k] at h
  norm_num [den,Q] at h
lemma invol {p : W} (n : p ≠ south) : turn (turn p) = p := by
  rw [turn,d_turn n,turn,add_sub_cancel_right,smul_smul]
  have h := (positive n).ne'
  rw [show (2/(4/den p)) * (2/den p) = 1 by field_simp;ring,one_smul,sub_add_cancel]
lemma identity (q : W) : Q q = den q - 2*q.2 - 1 := by
  rw [d_eq,Q];ring
lemma radius {p : W} (n : p ≠ south) : 1-Q (turn p) = 4*p.2/den p := by
  rw [identity,d_turn n]
  have e : (turn p).2 = 2/den p * (p.2+1) - 1 := by simp [turn,south,sub_eq_add_neg];ring
  rw [e]
  ring
lemma bounds {p : W} (n : p ≠ south) : (Q (turn p) ≤ 1 ↔ 0 ≤ p.2) ∧
    (Q (turn p) = 1 ↔ p.2 = 0) ∧ (Q (turn p) < 1 ↔ 0 < p.2) := by
  have a := positive n
  have e := (eq_div_iff a.ne').mp (radius n)
  constructor
  · constructor <;> intro k <;> nlinarith
  constructor <;> constructor <;> intro k <;> nlinarith
lemma smooth {p : W} (n : p ≠ south) : ContDiffAt ℝ ∞ turn p := by
  have d : ContDiff ℝ ∞ den := by
    have q : ContDiff ℝ ∞ Q := (((piU.contDiff.pow 2).add (piY.contDiff.pow 2)).add
      (piZ.contDiff.pow 2)).add (piT.contDiff.pow 2)
    exact q.comp (contDiff_id.sub contDiff_const)
  exact ((contDiffAt_const.div d.contDiffAt (positive n).ne').smul
    (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
lemma cont {p : W} (n : p ≠ south) : ContinuousAt turn p := (smooth n).continuousAt

end Ball

end BK.Geo.Skin
