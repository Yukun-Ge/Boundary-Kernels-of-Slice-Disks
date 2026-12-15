import BoundaryKernels.Subdivision

/-! Glue the small squares of a homotopy, first across a row and then
from row to row. Only the shared edges cancel. No factors are commuted. -/
noncomputable section
open scoped unitInterval
open Set
namespace BK.Geo.Grid.Weight
variable {X F : Type} [TopologicalSpace X] [Group F] {D : Cover X}
  (w : Weight D F) (H : C(I × I,X))

def Rect (a b c d : I) : Prop :=
  w.run (row H a) c d * w.run (col H d) a b =
    w.run (col H c) a b * w.run (row H b) c d

theorem cell {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d)
    (hs : ∃ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, H (s,t) ∈ D.patch i) :
    w.Rect H a b c d := by
  obtain ⟨i,hi⟩ := hs
  let K := H.comp (⟨fun r : I × I => (line a b r.1,line c d r.2),by fun_prop⟩ : C(I × I,I × I))
  have h := w.flat K ⟨i,fun st => hi _ (between hab st.1) _ (between hcd st.2)⟩
  have hr (s : I) : row K s = part (row H (line a b s)) c d := rfl
  have hc (t : I) : col K t = part (col H (line c d t)) a b := rfl
  have r (s : I) (h : s ∈ Icc a b) :
      w.run (row H s) c d = w.val (part (row H s) c d) :=
    w.single _ hcd ⟨i,fun t ht => hi _ h _ ht⟩
  have l (t : I) (h : t ∈ Icc c d) :
      w.run (col H t) a b = w.val (part (col H t) a b) :=
    w.single _ hab ⟨i,fun s hs => hi _ hs _ h⟩
  rw [hr,hr,hc,hc,at0,at0,at1,at1] at h
  rw [Rect,r _ (left_mem_Icc.mpr hab),r _ (right_mem_Icc.mpr hab),
    l _ (left_mem_Icc.mpr hcd),l _ (right_mem_Icc.mpr hcd)]
  exact h

theorem across {a b c d e : I} (h : w.Rect H a b c d) (k : w.Rect H a b d e) :
    w.Rect H a b c e := by
  unfold Rect at *
  rw [← w.add (row H a) c d e,← w.add (row H b) c d e,mul_assoc,k,← mul_assoc,h,mul_assoc]

theorem down {a b c d e : I} (h : w.Rect H a b d e) (k : w.Rect H b c d e) :
    w.Rect H a c d e := by
  unfold Rect at *
  rw [← w.add (col H e) a b c,← w.add (col H d) a b c,← mul_assoc,h,mul_assoc,k,mul_assoc]

theorem rectangle : w.Rect H 0 1 0 1 := by
  obtain ⟨t,h0,ht,⟨n,hn⟩,h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun i => H ⁻¹' D.patch i) (fun i => (D.opened i).preimage H.continuous)
    (fun x _ => mem_iUnion.mpr (D.covers (H x)))
  have cells (a b : ℕ) : w.Rect H (t a) (t (a+1)) (t b) (t (b+1)) := by
    obtain ⟨i,hi⟩ := h a b
    exact w.cell H (ht (Nat.le_succ a)) (ht (Nat.le_succ b))
      ⟨i,fun s hs u hu => hi (a := (s,u)) ⟨hs,hu⟩⟩
  have rows (a b : ℕ) : w.Rect H (t a) (t (a+1)) (t 0) (t b) := by
    induction b with
    | zero => simp [Rect]
    | succ b ih => exact w.across H ih (cells a b)
  have all (k : ℕ) : w.Rect H (t 0) (t k) (t 0) (t n) := by
    induction k with
    | zero => simp [Rect]
    | succ k ih => exact w.down H ih (rows k n)
  simpa only [h0,hn n le_rfl] using all n

theorem invariant {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    w.total p.toContinuousMap = w.total q.toContinuousMap := by
  obtain ⟨h⟩ := h
  let K := h.toHomotopy.toContinuousMap
  have h0 : row K 0 = p.toContinuousMap := ContinuousMap.ext fun t => h.apply_zero t
  have h1 : row K 1 = q.toContinuousMap := ContinuousMap.ext fun t => h.apply_one t
  have c0 : col K 0 = ContinuousMap.const I x := ContinuousMap.ext fun t => h.source t
  have c1 : col K 1 = ContinuousMap.const I y := ContinuousMap.ext fun t => h.target t
  have e := w.rectangle K
  change w.total (row K 0) * w.total (col K 1) = w.total (col K 0) * w.total (row K 1) at e
  simpa only [h0,h1,c0,c1,w.const,one_mul,mul_one] using e

def hol (x : X) : Pi1 x →* F where
  toFun := @Quotient.lift _ F (Path.Homotopic.setoid x x) (fun p => w.total p.toContinuousMap)
    (fun _ _ h => w.invariant h)
  map_one' := w.const x
  map_mul' a b := by
    obtain ⟨p,rfl⟩ := loop_rep a
    obtain ⟨q,rfl⟩ := loop_rep b
    exact w.trans p q

theorem on_loop {x : X} (p : Path x x) : w.hol x (loop p) = w.total p.toContinuousMap := rfl

end BK.Geo.Grid.Weight

