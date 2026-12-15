import BoundaryKernels.BirthMove
import BoundaryKernels.StraightBox

/-! Separate all four corners of the birth square from the chosen
surgery band. The gap can be chosen after the word, before any cap. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split
def gap (r : E) : ℝ := |(r.1.1-2)^2-1| + |r.1.2| + |r.2^2-1|
lemma cg : Continuous gap := by unfold gap;fun_prop
lemma gc {r : E} (h : ¬ 0 < gap r) :
    (r.1.1-2)^2 = 1 ∧ r.1.2 = 0 ∧ r.2^2 = 1 := by
  unfold gap at h
  have a := abs_nonneg ((r.1.1-2)^2-1)
  have b := abs_nonneg r.1.2
  have c := abs_nonneg (r.2^2-1)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),abs_eq_zero.mp (by linarith),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith))⟩
lemma corner_deleted {O : Set E} {r : E} (h : ¬ 0 < gap r) : r ∉ space O := by
  obtain ⟨a,b,c⟩ := gc h
  rintro ⟨_,(l|l)|l⟩
  · exact l b
  · rcases l with m|m|m|m <;> nlinarith
  obtain ⟨_,_,u,v⟩ := l
  nlinarith
variable {O : Set E} (a : Cuff.Box (space O))
def Away := ∀ r ∈ Cuff.tile, 0 < gap (a.q r)
lemma away {f : ℝ → E} {u : ℝ} (hu : 0 < u) (h : u < 1) (s : Tubular.Spine (space O) f)
    (d : Tubular.Carries a f u) : Away a := by
  rintro ⟨⟨x,y⟩,z⟩ ⟨hx,hy,hz⟩
  change y = 0 at hy
  subst y
  by_contra e
  have c := corner_deleted (O:=O) e
  have k : ¬ Cuff.Thin x := fun b => c ((a.links _).mpr (.inr b))
  have j := (gc e).2.2
  rw [d _ _ hx hz] at j
  have b : |u*z| < 1 := by
    rw [abs_mul,abs_of_pos hu]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hu.le (abs_le.mpr hz)) h
  obtain ⟨lo,hi⟩ := abs_lt.mp b
  have eq : x = -1 ∨ x = 1 := by
    rcases hx.1.eq_or_lt with g|g
    · exact .inl g.symm
    exact .inr (hx.2.eq_or_lt.resolve_right fun v => k ⟨g,v⟩)
  rcases eq with rfl|rfl
  · norm_num [sheet,s.left,Fusion.line] at j
    rcases j with j|j <;> linarith
  norm_num [sheet,s.right,Fusion.line] at j
  rcases j with j|j <;> linarith

variable (c : Size) (w : Width)
lemma hits {r : ℝ} (e : 2-c.a ≤ r) : 2 ≤ lip c r := by
  have b : 2 ≤ (r-c.a)/(1-c.a) := (le_div_iff₀ (posd c)).mpr (by linarith)
  rw [lip,on (by linarith)]
  exact b

lemma rim_fixed {r : E} (k : 2*(1-c.a)+w.val < gap r) : rimMap c w r = r := by
  obtain ⟨x,rfl⟩ := home.surjective r
  let p := (x,(1:I))
  suffices raise c w p = p by
    change (lift c w (localize p)).1 = _
    rw [lifted,this]
    rfl
  by_cases b : X p ≤ c.a ∨ Z p ≤ c.a
  · exact corner c w p rfl b
  by_cases v : 2-c.a ≤ X p ∨ 2-c.a ≤ Z p
  · exact stop c w p (v.imp (hits c) (hits c))
  by_cases y : w.val ≤ |Y p|
  · exact fixed _ _ (.inr (weight_out w y))
  push_neg at b v
  have g : gap (home x) = |X p-1| + |Y p| + |Z p-1| := by
    change |(2+x.1.1-2)^2-1| + |x.1.2| + |x.2^2-1| = _
    rw [add_sub_cancel_left];rfl
  rw [g] at k
  have e : |X p-1| < 1-c.a := abs_lt.mpr ⟨by linarith [b.1],by linarith [v.1]⟩
  have j : |Z p-1| < 1-c.a := abs_lt.mpr ⟨by linarith [b.2],by linarith [v.2]⟩
  linarith

def Quiet := ∀ r ∈ Cuff.tile, ∀ᶠ x in 𝓝 (a.q r), rimMap c w x = x
theorem avoid (h : Away a) : ∃ c w, Quiet a c w := by
  have n : Cuff.tile.Nonempty := ⟨((0,0),0),by norm_num [Cuff.tile]⟩
  obtain ⟨p,hp,minp⟩ := Cuff.compact.exists_isMinOn n (cg.comp a.emb.continuous).continuousOn
  let δ := min (1/2) (gap (a.q p)/4)
  have l : 0 < δ := lt_min (by norm_num) (div_pos (h p hp) (by norm_num))
  have m : δ ≤ 1/2 := min_le_left .. 
  have u : δ ≤ gap (a.q p)/4 := min_le_right ..
  let c : Size := ⟨1-δ,by linarith,by linarith⟩
  let w : Width := ⟨δ,l⟩
  refine ⟨c,w,fun r hr => ?_⟩
  have z : gap (a.q p) ≤ gap (a.q r) := minp hr
  have v : 2*(1-c.a)+w.val < gap (a.q r) := by change 2*(1-(1-δ))+δ < _;linarith
  filter_upwards [cg.continuousAt.eventually (lt_mem_nhds v)] with x hx
  exact rim_fixed c w hx

end BK.Geo.Round
