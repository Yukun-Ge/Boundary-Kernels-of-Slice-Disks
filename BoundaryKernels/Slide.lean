import BoundaryKernels.Clock

/-! A symmetric bounded slide along orbits. There is no derivative or
smoothness assumption on the first defining function. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X]

structure Orbit (X : Type) [TopologicalSpace X] where
  act : ℝ → X → X
  cont : Continuous (fun q : X × ℝ => act q.2 q.1)
  zero : ∀ p, act 0 p = p
  add : ∀ r s p, act r (act s p) = act (r+s) p
  weight : X → ℝ
  cw : Continuous weight
  wn : ∀ p, 0 ≤ weight p
  wo : ∀ p, weight p ≤ 1
  inv : ∀ r p, weight (act r p) = weight p

structure Gauge (a : Orbit X) where
  f : X → ℝ
  cont : Continuous f
  inc : ∀ p s, 0 < s → f p ≤ f (a.act s p)
  cross : ∀ p, f p = 0 → ∀ s, 0 < s → 0 < f (a.act s p)

def test (w x y s : ℝ) := (1-w)*s + w*(y-x+s*(|x|+|y|))

lemma ends (x y : ℝ) {w : ℝ} (l : 0 ≤ w) (h : w ≤ 1) :
    test w x y (-1) ≤ 0 ∧ 0 ≤ test w x y 1 := by
  have k := mul_nonpos_of_nonneg_of_nonpos l
    (show y-x+ -1*(|x|+|y|) ≤ 0 by linarith [le_abs_self y,neg_le_abs x])
  have j := mul_nonneg l
    (show 0 ≤ y-x+1*(|x|+|y|) by linarith [le_abs_self x,neg_le_abs y])
  unfold test
  constructor <;> linarith

lemma step_le {w x y z s : ℝ} (n : 0 ≤ w) (t : s ∈ Icc (-1:ℝ) 1)
    (e : y ≤ z) : test w x y s ≤ test w x z s := by
  unfold test
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ n
  have h := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub z y) (sub_nonneg.mpr t.2)
  have k := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub y z) (sub_nonneg.mpr t.1)
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)] at k
  linarith

lemma flat_test {w x y s t : ℝ} (n : 0 ≤ w) (v : w ≤ 1) (e : s < t)
    (h : test w x y t ≤ test w x y s) : y = 0 := by
  by_contra he
  have f : 0 < (1-w) + w*(|x|+|y|) := by
    rcases v.eq_or_lt with rfl|r
    · simp only [sub_self,zero_add,one_mul]
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr he)
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr r)
        (mul_nonneg n (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  unfold test at h
  linarith [mul_pos (sub_pos.mpr e) f]

variable {a : Orbit X} (d g : Gauge a)

def balance (p : X) (s : ℝ) := test (a.weight p) (d.f p) (g.f (a.act s p)) s
lemma continuous_balance : Continuous (fun q : X × ℝ => balance d g q.1 q.2) := by
  have u := a.cw.comp (continuous_fst : Continuous (Prod.fst : X × ℝ → X))
  have v := d.cont.comp (continuous_fst : Continuous (Prod.fst : X × ℝ → X))
  have z := g.cont.comp a.cont
  exact ((continuous_const.sub u).mul continuous_snd).add
    (u.mul ((z.sub v).add (continuous_snd.mul (v.abs.add z.abs))))

lemma root (p : X) : ∃ s ∈ Icc (-1:ℝ) 1, balance d g p s = 0 := by
  have c : Continuous (balance d g p) :=
    (continuous_balance d g).comp (continuous_const.prodMk continuous_id)
  exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) c.continuousOn
    ⟨(ends _ _ (a.wn p) (a.wo p)).1,(ends _ _ (a.wn p) (a.wo p)).2⟩

lemma ordered (p : X) {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1)
    (u : balance d g p s = 0) (v : balance d g p t = 0) : t ≤ s := by
  by_contra! e
  have j := g.inc (a.act s p) (t-s) (sub_pos.mpr e)
  rw [a.add,sub_add_cancel] at j
  unfold balance at u v
  have k := flat_test (a.wn p) (a.wo p) e ((step_le (x:=d.f p) (a.wn p) ht j).trans (v.trans u.symm).le)
  have l := flat_test (a.wn p) (a.wo p) e ((v.trans u.symm).le.trans (step_le (a.wn p) hs j))
  have w := g.cross _ k (t-s) (sub_pos.mpr e)
  rw [a.add,sub_add_cancel,l] at w
  exact lt_irrefl _ w

def shift (p : X) := Classical.choose (root d g p)
lemma spec (p : X) : shift d g p ∈ Icc (-1:ℝ) 1 ∧ balance d g p (shift d g p) = 0 :=
  Classical.choose_spec (root d g p)
lemma unique (p : X) {s : ℝ} (t : s ∈ Icc (-1:ℝ) 1) (h : balance d g p s = 0) :
    shift d g p = s :=
  le_antisymm (ordered d g p t (spec d g p).1 h (spec d g p).2)
    (ordered d g p (spec d g p).1 t (spec d g p).2 h)

lemma continuous_shift : Continuous (shift d g) := by
  let K := Icc (-1:ℝ) 1
  let f : X × K → X × ℝ := fun q => (q.1,q.2.val)
  have cf : Continuous f := continuous_fst.prodMk continuous_snd.subtype_val
  refine continuous_iff_isClosed.mpr fun T hT => ?_
  let S := {p : X × K | balance d g p.1 p.2 = 0} ∩ (f ⁻¹' (univ ×ˢ T))
  have c : IsClosed S := (isClosed_eq ((continuous_balance d g).comp cf)
    continuous_const).inter ((isClosed_univ.prod hT).preimage cf)
  have e : (shift d g) ⁻¹' T = Prod.fst '' S := by
    ext p
    constructor
    · intro h
      exact ⟨(p,⟨_,(spec d g p).1⟩),⟨(spec d g p).2,mem_univ _,h⟩,rfl⟩
    · rintro ⟨⟨p,r⟩,⟨u,_,v⟩,rfl⟩
      change shift d g p ∈ T
      rw [unique d g p r.property u]
      exact v
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ c

def move (p : X) := a.act (shift d g p) p
lemma cmove : Continuous (move d g) := a.cont.comp (continuous_id.prodMk (continuous_shift d g))
lemma undo (p : X) : move g d (move d g p) = p := by
  let s := shift d g p
  have k : a.act (-s) (move d g p) = p := by
    change a.act (-s) (a.act s p) = p
    rw [a.add,neg_add_cancel,a.zero]
  have hs := (spec d g p).1
  have m : balance g d (move d g p) (-s) = 0 := by
    rw [balance,k,move,a.inv]
    have q := (spec d g p).2
    unfold balance test at q
    unfold test s
    linarith
  change a.act (shift g d _) _ = _
  rw [unique g d _ ⟨by unfold s;linarith [hs.2],by unfold s;linarith [hs.1]⟩ m]
  exact k

def slide : X ≃ₜ X where
  toFun := move d g
  invFun := move g d
  left_inv := undo d g
  right_inv := undo g d
  continuous_toFun := cmove d g
  continuous_invFun := cmove g d

lemma fixed {p : X} (h : d.f p = g.f p ∨ a.weight p = 0) : slide d g p = p := by
  change a.act (shift d g p) p = p
  rw [unique d g p (show (0:ℝ) ∈ Icc (-1) 1 by norm_num) (by
    rw [balance,a.zero];rcases h with h|h <;> simp [test,h]),a.zero]

def Straddles : Prop :=
  (∀ p, d.f p ≤ 0 → g.f (a.act (-1) p) < 0) ∧
  (∀ p, 0 ≤ d.f p → 0 < g.f (a.act 1 p))

lemma zero_to (e : Straddles d g) (p : X) (w : a.weight p = 1) (z : d.f p = 0) :
    g.f (slide d g p) = 0 := by
  have r := (spec d g p).2
  rw [balance,w,z] at r
  change g.f (a.act (shift d g p) p) = 0
  rcases lt_trichotomy (g.f (a.act (shift d g p) p)) 0 with h|h|h
  · rw [test,abs_zero,abs_of_neg h] at r
    have t : shift d g p = 1 := by
      have b : (shift d g p - 1)*g.f (a.act (shift d g p) p) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right h.ne)
    rw [t] at h
    exact False.elim (not_lt.mpr (e.2 p z.ge).le h)
  · exact h
  · rw [test,abs_zero,abs_of_pos h] at r
    have t : shift d g p = -1 := by
      have b : (shift d g p - -1)*g.f (a.act (shift d g p) p) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right h.ne')
    rw [t] at h
    exact False.elim (not_lt.mpr (e.1 p z.le).le h)

lemma symmetric (e : Straddles d g) : Straddles g d := by
  constructor
  · intro p h
    apply lt_of_not_ge
    intro b
    have c := e.2 _ b
    rw [a.add,add_neg_cancel,a.zero] at c
    exact not_le.mpr c h
  · intro p h
    apply lt_of_not_ge
    intro b
    have c := e.1 _ b
    rw [a.add,neg_add_cancel,a.zero] at c
    exact not_le.mpr c h

lemma zero_iff (e : Straddles d g) (p : X) (w : a.weight p = 1) :
    g.f (slide d g p) = 0 ↔ d.f p = 0 := by
  refine ⟨fun b => ?_,zero_to d g e p w⟩
  have t : a.weight (slide d g p) = 1 := (a.inv _ _).trans w
  have k := zero_to g d (symmetric d g e) _ t b
  change d.f ((slide d g).symm (slide d g p)) = 0 at k
  simpa using k

end BK.Geo.Round
