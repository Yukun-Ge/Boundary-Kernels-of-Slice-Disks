import BoundaryKernels.EndArch

/-! Uniform physical neighborhoods for the two comparison triangles.
Only the stated local hypotheses on the old complement enter. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))
variable (e i : Bool)

def Square (d : ℝ) (e : Bool) (p : E) : Prop :=
  (centreX e - d ≤ p.1.1 ∧ p.1.1 ≤ centreX e + d) ∧
    (-d ≤ p.1.2 ∧ p.1.2 ≤ d) ∧ p.2 = 0

def Room (O : Set E) (d : ℝ) : Prop :=
  ∀ (e : Bool) (p : E), Square d e p → (p.1.1 ≠ centreX e ∨ p.1.2 ≠ 0) → p ∈ space O

theorem room (h : Old O) : ∃ d, Fusion.Gap (space O) d ∧ Room O d := by
  have g := straight h
  obtain ⟨d,j⟩ := Fusion.gap g
  obtain ⟨l,hl,ul⟩ := Metric.mem_nhds_iff.mp g.left
  obtain ⟨r,hr,ur⟩ := Metric.mem_nhds_iff.mp g.right
  let b := min d (min (l/2) (r/2))
  have hb : b ≤ d := min_le_left ..
  have pb : 0 < b := lt_min j.pos (lt_min (half_pos hl) (half_pos hr))
  have bl : b < l := ((min_le_right d _).trans (min_le_left ..)).trans_lt (half_lt_self hl)
  have br : b < r := ((min_le_right d _).trans (min_le_right ..)).trans_lt (half_lt_self hr)
  refine ⟨b,⟨pb,hb.trans_lt j.small,fun t u v => j.L t u (v.trans hb),
    fun t u v => j.R t (by linarith) v⟩,?_⟩
  intro e p hp hn
  obtain ⟨⟨a,b'⟩,⟨c,k⟩,z⟩ := hp
  have d0 : dist p (Fusion.line (centreX e)) ≤ b := by
    simp only [Fusion.line,Prod.dist_eq,Real.dist_eq,max_le_iff,z,sub_zero,abs_zero,abs_le]
    exact ⟨⟨⟨by linarith,by linarith⟩,c,k⟩,pb.le⟩
  have n : p.1 ≠ (Fusion.line (centreX e)).1 := by
    intro u
    exact hn.elim (fun t => t (congrArg Prod.fst u)) (fun t => t (congrArg Prod.snd u))
  cases e
  · exact (ul (Metric.mem_ball.mpr (d0.trans_lt bl))).mpr n
  · exact (ur (Metric.mem_ball.mpr (d0.trans_lt br))).mpr n

lemma lerp_closed {x y b c : ℝ} (l : b ≤ x ∧ x ≤ c) (r : b ≤ y ∧ y ≤ c) (t : I) :
    b ≤ lerp t x y ∧ lerp t x y ≤ c := by
  have u := sub_nonneg.mpr t.2.2
  unfold lerp
  constructor
  · linarith [mul_le_mul_of_nonneg_left l.1 u,mul_le_mul_of_nonneg_left r.1 t.2.1]
  · linarith [mul_le_mul_of_nonneg_left l.2 u,mul_le_mul_of_nonneg_left r.2 t.2.1]

lemma Square.line {e : Bool} {p q : E} (x : Square d e p) (y : Square d e q) (t : I) :
    Square d e (segment p q t) :=
  ⟨lerp_closed x.1 y.1 t,lerp_closed x.2.1 y.2.1 t,by simp [segment,lerp,x.2.2,y.2.2]⟩

def outer (e : Bool) (p : E) := 0 < s e * (p.1.1-centreX e)
def above (i : Bool) (p : E) := 0 < s i * p.1.2
def vertex (d : ℝ) (e i : Bool) : E := ((if e then 1+d else -d,if i then d else -d),0)

include j in
lemma vertex_ok : Square d e (vertex d e i) ∧ outer e (vertex d e i) ∧ above i (vertex d e i) := by
  cases e <;> cases i <;> simp [Square,outer,above,vertex,s,centreX] <;>
    repeat' first | constructor | linarith [j.pos]

lemma base_ok : Square d e (atEnd j e).val ∧ (atEnd j e).val.1.2 = 0 ∧
    (atEnd j e).val.1.1 ≠ centreX e := by
  cases e <;> simp [Square,atEnd,Fusion.start,Fusion.stop,Fusion.line,centreX] <;>
    repeat' first | constructor | linarith [j.pos]

lemma outer.line {e : Bool} {p q : E} (x : outer e p) (y : outer e q) (t : I) :
    outer e (segment p q t) := by
  have h := pos x y t
  change 0 < s e * (lerp t p.1.1 q.1.1 - centreX e)
  convert h using 1
  unfold lerp
  ring

lemma above.line {i : Bool} {p q : E} (x : above i p) (y : above i q) (t : I) :
    above i (segment p q t) := by
  have h := pos x y t
  change 0 < s i * lerp t p.1.2 q.1.2
  convert h using 1
  unfold lerp
  ring

lemma outer.ne {e : Bool} {p : E} (x : outer e p) : p.1.1 ≠ centreX e :=
  sub_ne_zero.mp (right_ne_zero_of_mul (ne_of_gt x))
lemma above.ne {i : Bool} {p : E} (x : above i p) : p.1.2 ≠ 0 :=
  right_ne_zero_of_mul (ne_of_gt x)

end BK.Geo.Split.Ends
