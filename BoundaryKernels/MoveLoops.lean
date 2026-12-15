import BoundaryKernels.FixedTriangle

/-! The outer endpoint is allowed to move. Insert a constant middle
piece opposite the vertical side, then interpolate the *whole based loop*.
At a non-endpoint the transverse signs agree. On the vertical side
both points are strictly beyond the deleted axis. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))
variable (e i : Bool) (b : Room O d) (H : Controlled d a)
variable {x y z u v w : space O}

def Safe (p : Path x y) (q : Path u v) : Prop :=
  ∀ t r : I, segment (p t).val (q t).val r ∈ space O

lemma Safe.rev {p : Path x y} {q : Path u v} (h : Safe p q) :
    Safe p.symm q.symm := fun _ _ => h _ _

lemma Safe.join {p : Path x y} {q : Path u v} {p' : Path y z} {q' : Path v w}
    (h : Safe p q) (h' : Safe p' q') : Safe (p.trans p') (q.trans q') := by
  intro t r
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact h _ _
  · exact h' _ _

lemma Safe.eq {p q : Path x x} (h : Safe p q) : loop p = loop q := by
  change route p = route q
  apply Quotient.sound
  change p.Homotopic q
  refine ⟨{
    toFun := fun k => ⟨segment (p k.2).val (q k.2).val k.1,h k.2 k.1⟩
    continuous_toFun := by unfold segment lerp;fun_prop
    map_zero_left := fun _ => Subtype.ext (segment0 _ _)
    map_one_left := fun _ => Subtype.ext (segment1 _ _)
    prop' := ?_ }⟩
  intro r t ht
  apply Subtype.ext
  change segment (p t).val (q t).val r = (p t).val
  rcases ht with ht|ht
  · subst t;rw [p.source,q.source,seg_eq]
  · change t = 1 at ht
    subst t;rw [p.target,q.target,seg_eq]

lemma safe_arch : Safe (arch j a e i H) (slope j e i b).symm := by
  intro t r
  by_cases ht : (t:ℝ) = 0
  · rw [show t = 0 from Subtype.ext ht,Path.source,Path.source,seg_eq]
    exact (atEnd j e).property
  by_cases ht' : (t:ℝ) = 1
  · rw [show t = 1 from Subtype.ext ht',Path.target,Path.target]
    exact b e _ ((tip_square j a e H).line (vertex_ok j e i).1 r)
      (.inl ((tip_outer a e H).line (vertex_ok j e i).2.1 r).ne)
  have l := arch_ok j a e i H t
  have r1 : Square d e ((slope j e i b).symm t).val :=
    (vertex_ok j e i).1.line (base_ok j e).1 (σ t)
  have r2 : above i ((slope j e i b).symm t).val :=
    slope_sign j e i (σ t) (by change 1 - (t:ℝ) ≠ 1;intro he;exact ht (by linarith))
  exact b e _ (l.1.line r1 r) (.inr ((l.2 ht ht').line r2 r).ne)

include H in
lemma safe_bar : Safe (Path.refl (tip a e)) (bar j e b) := by
  intro t r
  have l : Square d e (bar j e b t).val :=
    (vertex_ok j e false).1.line (vertex_ok j e true).1 t
  have k : outer e (bar j e b t).val :=
    (vertex_ok j e false).2.1.line (vertex_ok j e true).2.1 t
  exact b e _ ((tip_square j a e H).line l r) (.inl ((tip_outer a e H).line k r).ne)

theorem compare_loops : loop (smallLoop j a e H) = loop (triangle j e b) :=
  ((safe_arch j a e false b H).join
    ((safe_bar j a e b H).join (safe_arch j a e true b H).rev)).eq

include H in
theorem match_end (l : Path (atEnd j e) a.centre) (hl : ∀ i, Within a i l) :
    along (route l) (around a e) = loop (triangle j e b) :=
  (smallLoop_eq j a e H l hl).trans (compare_loops j a e b H)

end BK.Geo.Split.Ends
