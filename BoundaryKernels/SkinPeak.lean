import BoundaryKernels.SkinGlue

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

/- A square inserted in a collar, modeled as a triangular extension. -/
def clamp (x y : ℝ) := min y (max (-y) x)
def xof (x t : ℝ) := x - clamp x t / 2
def yof (x t : ℝ) := t - min |x| t / 2
def backx (x y : ℝ) := x + clamp x y
def backt (x y : ℝ) := y + min |x| y

lemma part0 {x t : ℝ} (h : 0 ≤ t) (g : x ≤ -t) :
    clamp x t = -t ∧ min |x| t = t ∧ max |x| t = -x ∧ |x| = -x := by
  rw [clamp,abs_of_nonpos (by linarith : x ≤ 0),max_eq_left (by linarith : x ≤ -t)]
  exact ⟨min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith), rfl⟩

lemma part1 {x t : ℝ} (h : 0 ≤ t) (g : -t ≤ x ∧ x ≤ 0) :
    clamp x t = x ∧ min |x| t = -x ∧ max |x| t = t ∧ |x| = -x := by
  obtain ⟨l,r⟩ := g
  rw [clamp,abs_of_nonpos (by linarith : x ≤ 0),max_eq_right (by linarith : -t ≤ x)]
  exact ⟨min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith), rfl⟩

lemma part2 {x t : ℝ} (h : 0 ≤ t) (g : 0 ≤ x ∧ x ≤ t) :
    clamp x t = x ∧ min |x| t = x ∧ max |x| t = t ∧ |x| = x := by
  obtain ⟨l,r⟩ := g
  rw [clamp,abs_of_nonneg (by linarith : 0 ≤ x),max_eq_right (by linarith : -t ≤ x)]
  exact ⟨min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith), rfl⟩

lemma part3 {x t : ℝ} (h : 0 ≤ t) (g : t ≤ x) :
    clamp x t = t ∧ min |x| t = t ∧ max |x| t = x ∧ |x| = x := by
  rw [clamp,abs_of_nonneg (by linarith : 0 ≤ x),max_eq_right (by linarith : -t ≤ x)]
  exact ⟨min_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith), rfl⟩

lemma down {x t : ℝ} (h : 0 ≤ t) :
    backx (xof x t) (yof x t) = x ∧ backt (xof x t) (yof x t) = t ∧
    |xof x t| + yof x t = max |x| t ∧ 0 ≤ yof x t ∧
    (yof x t = 0 ↔ t = 0) := by
  have k : min |x| t ≤ t := min_le_right .. 
  have g := le_min (abs_nonneg x) h
  have m : 0 ≤ yof x t ∧ (yof x t = 0 ↔ t = 0) := by
    unfold yof
    exact ⟨by linarith,by constructor <;> intro <;> linarith⟩
  suffices backx (xof x t) (yof x t) = x ∧ backt (xof x t) (yof x t) = t ∧
      |xof x t| + yof x t = max |x| t from ⟨this.1,this.2.1,this.2.2,m⟩
  have cuts : (x ≤ -t) ∨ (-t ≤ x ∧ x ≤ 0) ∨ (0 ≤ x ∧ x ≤ t) ∨ t ≤ x := by
    by_cases a : x ≤ -t
    · exact .inl a
    by_cases b : x ≤ 0
    · exact .inr (.inl ⟨by linarith,b⟩)
    exact .inr (.inr ((le_total x t).imp_left fun e => ⟨by linarith,e⟩))
  rcases cuts with v|v|v|v
  · obtain ⟨a,b,c,d⟩ := part0 h v
    obtain ⟨aa,bb,_,dd⟩ := part0 (x:=x-(-t)/2) (t:=t-(t)/2)
      (by linarith) (by linarith)
    simp only [backx,backt,xof,yof,a,b,c,aa,bb]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨a,b,c,d⟩ := part1 h v
    obtain ⟨l,r⟩ := v
    obtain ⟨aa,bb,_,dd⟩ := part1 (x:=x-(x)/2) (t:=t-(-x)/2)
      (by linarith) (by constructor <;> linarith)
    simp only [backx,backt,xof,yof,a,b,c,aa,bb]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨a,b,c,d⟩ := part2 h v
    obtain ⟨l,r⟩ := v
    obtain ⟨aa,bb,_,dd⟩ := part2 (x:=x-(x)/2) (t:=t-(x)/2)
      (by linarith) (by constructor <;> linarith)
    simp only [backx,backt,xof,yof,a,b,c,aa,bb]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨a,b,c,d⟩ := part3 h v
    obtain ⟨aa,bb,_,dd⟩ := part3 (x:=x-(t)/2) (t:=t-(t)/2)
      (by linarith) (by linarith)
    simp only [backx,backt,xof,yof,a,b,c,aa,bb]
    (repeat' apply And.intro) <;> linarith

lemma up {x t : ℝ} (h : 0 ≤ t) (limit : |x|+t ≤ 1) :
    xof (backx x t) (backt x t) = x ∧ yof (backx x t) (backt x t) = t ∧
    backx x t ∈ Icc (-1:ℝ) 1 ∧ backt x t ∈ I := by
  have g := le_min (abs_nonneg x) h
  have n := min_le_left |x| t
  have h0 : backt x t ∈ I := ⟨by unfold backt;linarith,by unfold backt;linarith⟩
  suffices xof (backx x t) (backt x t) = x ∧ yof (backx x t) (backt x t) = t ∧
      backx x t ∈ Icc (-1:ℝ) 1 from ⟨this.1,this.2.1,this.2.2,h0⟩
  have cuts : (x ≤ -t) ∨ (-t ≤ x ∧ x ≤ 0) ∨ (0 ≤ x ∧ x ≤ t) ∨ t ≤ x := by
    by_cases a : x ≤ -t
    · exact .inl a
    by_cases b : x ≤ 0
    · exact .inr (.inl ⟨by linarith,b⟩)
    exact .inr (.inr ((le_total x t).imp_left fun e => ⟨by linarith,e⟩))
  rcases cuts with v|v|v|v
  · obtain ⟨a,b,c,d⟩ := part0 h v
    obtain ⟨aa,bb,_,dd⟩ := part0 (x:=x+(-t)) (t:=t+(t))
      (by linarith) (by linarith)
    rw [d] at limit
    simp only [xof,yof,backx,backt,mem_Icc,a,b,aa,bb]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨a,b,c,d⟩ := part1 h v
    obtain ⟨l,r⟩ := v
    obtain ⟨aa,bb,_,dd⟩ := part1 (x:=x+(x)) (t:=t+(-x))
      (by linarith) (by constructor <;> linarith)
    rw [d] at limit
    simp only [xof,yof,backx,backt,mem_Icc,a,b,aa,bb]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨a,b,c,d⟩ := part2 h v
    obtain ⟨l,r⟩ := v
    obtain ⟨aa,bb,_,dd⟩ := part2 (x:=x+(x)) (t:=t+(x))
      (by linarith) (by constructor <;> linarith)
    rw [d] at limit
    simp only [xof,yof,backx,backt,mem_Icc,a,b,aa,bb]
    (repeat' apply And.intro) <;> linarith
  · obtain ⟨a,b,c,d⟩ := part3 h v
    obtain ⟨aa,bb,_,dd⟩ := part3 (x:=x+(t)) (t:=t+(t))
      (by linarith) (by linarith)
    rw [d] at limit
    simp only [xof,yof,backx,backt,mem_Icc,a,b,aa,bb]
    (repeat' apply And.intro) <;> linarith

end BK.Geo.Skin
