import BoundaryKernels.Deleted
import BoundaryKernels.CornerGap

/-! Both events as literal subsets of the same space times the unit
interval. Their neighboring end levels are equal, including the marking. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Cuff
variable (c : Size) (w : Width) {O : Set E} (h : Old O) (a : Box (space O))

def vertical := (rimMap c w).prodCongr (Homeomorph.refl I)
def changeBand := (onBand w a).trans (vertical c w)
def saddleOpen := carry (changeBand c w a) a.exterior
def exitMap := (bandEnd w a).trans (rimMap c w)

lemma under (r : E) : changeBand c w a (r,0) = (rimMap c w r,0) := by
  rw [changeBand,Homeomorph.trans_apply,based];rfl
lemma over (r : E) : changeBand c w a (r,1) = (exitMap c w a r,1) := by
  rw [changeBand,Homeomorph.trans_apply,band_top];rfl
lemma band_moved (r : E) (t : I) :
    (rimMap c w r,t) ∈ saddleOpen c w a ↔ (r,t) ∈ neckOpen w a := by
  change (vertical c w (r,t)) ∈ carry (changeBand c w a) a.exterior ↔ _
  simp only [carry,mem_setOf_eq,changeBand,Homeomorph.symm_trans_apply,
    Homeomorph.symm_apply_apply,neckOpen]
lemma saddle_formula (p : P) :
    (rimMap c w (a.q p.1),p.2) ∈ saddleOpen c w a ↔ ¬(Y p = 0 ∧ bandRd p = 0) :=
  (band_moved c w a _ _).trans (saddle_local w a p)

lemma saddle_near (e : Quiet a c w) (r : E) (j : r ∈ tile) :
    ∀ᶠ s in 𝓝 r, ∀ t : I,
      (a.q s,t) ∈ saddleOpen c w a ↔ ¬(s.1.2 = 0 ∧ eqn c false s.1.1 s.2 t = 0) := by
  filter_upwards [a.emb.continuous.continuousAt.eventually (e r j)] with s hs
  intro t
  rw [←hs]
  exact saddle_formula c w a (s,t)
lemma away_neck {r : E} (n : r ∉ a.q '' tile) (t : I) :
    (r,t) ∈ neckOpen w a ↔ r ∈ space O := by
  by_cases v : r ∈ range a.q
  swap
  · exact saddle_outside w a v _
  obtain ⟨p,rfl⟩ := v
  let q : P := (p,t)
  have j : p ∉ tile := fun b => n (mem_image_of_mem _ b)
  rw [a.links,show miss p ↔ _ from ms q,thin]
  change atChart a.q q ∈ neckOpen w a ↔ (Y q ≠ 0 ∨ 1 < X q) ∨ X q < 1
  rw [saddle_local,bandRd,handle]
  by_cases m : Y q = 0
  swap
  · tauto
  by_cases b : 1 < X q
  · have l := mul_nonneg (un (T q)) (rn (1-Z q))
    exact iff_of_true (fun k => by linarith [k.2]) (.inl (.inr b))
  have z : 1 < Z q := by
    apply lt_of_not_ge
    intro y
    have x : p.1.1^2 ≤ 1 := not_lt.mp b
    have u : p.2^2 ≤ 1 := y
    exact j ⟨⟨by nlinarith,by nlinarith⟩,m,by constructor <;> nlinarith⟩
  rw [off (sub_nonpos.mpr z.le),mul_zero,add_zero,sub_eq_zero]
  simp only [m,true_and,ne_eq,not_true_eq_false,false_or,ne_iff_lt_or_gt,not_false_eq_true]
  exact ⟨fun k => k.elim Or.inr Or.inl,fun k => k.elim Or.inr Or.inl⟩

lemma unaltered (e : Quiet a c w) {r : E} (n : r ∉ a.q '' tile) (t : I) :
    (r,t) ∈ saddleOpen c w a ↔ (r,1) ∈ capOpen c w h := by
  obtain ⟨x,rfl⟩ := (rimMap c w).surjective r
  have k : x ∉ a.q '' tile := by
    rintro ⟨p,hp,rfl⟩
    rw [(e p hp).self_of_nhds] at n
    exact n (mem_image_of_mem _ hp)
  rw [band_moved,away_neck w a k,capOpen,←at_top,carried]
  rw [formula]
  change x ∈ O ∧ (Clear x ∨ In x) ↔ x ∈ O ∧ ((1:ℝ) < 1/2 ∨ Clear x ∨
    (1:ℝ)/2 < 1 ∧ In x)
  norm_num

lemma birth_constant (r : E) {t s : I} (k : u t = u s) :
    (r,t) ∈ capOpen c w h ↔ (r,s) ∈ capOpen c w h := by
  obtain ⟨x,rfl⟩ := home.surjective r
  change localize (x,t) ∈ capOpen c w h ↔ localize (x,s) ∈ capOpen c w h
  rw [birth_local,birth_local]
  simp only [birthRd,addTop,Y,T,X,Z,k]
lemma neck_constant (r : E) {t s : I} (k : u t = u s) :
    (r,t) ∈ saddleOpen c w a ↔ (r,s) ∈ saddleOpen c w a := by
  obtain ⟨x,rfl⟩ := (rimMap c w).surjective r
  by_cases v : x ∈ range a.q
  · obtain ⟨p,rfl⟩ := v
    rw [saddle_formula c w a (p,t),saddle_formula c w a (p,s)]
    simp only [bandRd,handle,Y,T,X,Z,k]
  rw [band_moved,band_moved,saddle_outside w a v,saddle_outside w a v]

lemma seam (x : E) : (rimMap c w x,1) ∈ capOpen c w h ↔ x ∈ space O := by
  rw [capOpen,←at_top,carried,formula]
  change x ∈ O ∧ ((1:ℝ) < 1/2 ∨ Clear x ∨ (1:ℝ)/2 < 1 ∧ In x) ↔ x ∈ O ∧ (Clear x ∨ In x)
  norm_num
lemma bottom (x : E) : (x,0) ∈ capOpen c w h ↔ x ∈ O := by
  exact ((congrArg (fun p => p ∈ capOpen c w h) (lower_fixed c w x).symm).to_iff).trans
    ((carried _ _ _).trans ((formula h _ _).trans
      (and_iff_left (.inl (show (0:ℝ) < 1/2 by norm_num)))))
lemma entry (x : E) : (rimMap c w x,0) ∈ saddleOpen c w a ↔ x ∈ space O := by
  rw [saddleOpen,←under,carried]
  change x ∈ a.Z ∨ Cut.low 0 ∧ x ∈ space O ∨ Cut.high 0 ∧ x ∈ a.B ↔ _
  exact ⟨fun d => d.elim (fun j => j.1) (fun j => j.elim And.right
    (fun m => False.elim (not_lt.mpr Cut.lo.le m.1))),fun d => .inr (.inl ⟨Cut.lo,d⟩)⟩
lemma finish (x : E) : (exitMap c w a x,1) ∈ saddleOpen c w a ↔ x ∈ a.B := by
  rw [saddleOpen,←over,carried]
  change x ∈ a.Z ∨ Cut.low 1 ∧ x ∈ space O ∨ Cut.high 1 ∧ x ∈ a.B ↔ _
  exact ⟨fun d => d.elim Or.inl (fun j => j.elim
    (fun m => False.elim (not_lt.mpr Cut.hi.le m.1)) And.right),fun d => .inr (.inr ⟨Cut.hi,d⟩)⟩
end BK.Geo.Round
