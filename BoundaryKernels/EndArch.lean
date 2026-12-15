import BoundaryKernels.StraightBox

/-! Replace each angular half contour by a parabolic arc wholly
in the straight collar. This changes the paths by based homotopy. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Tubular
variable {O : Set E} {d : ℝ} (j : Fusion.Gap (space O) d) (a : Cuff.Box (space O))
variable (e i : Bool)

def atEnd : space O := if e then Fusion.stop j else Fusion.start j
def centreX (e : Bool) : ℝ := if e then 1 else 0
def runX (d : ℝ) (t : I) := lerp t (R d) 2
def rise (t : I) := (t:ℝ)*(1-t)
def bow (d : ℝ) (e i : Bool) (t : I) : E := ((s e * runX d t,s i * rise t),0)

include j in
lemma xrange (t : I) : R d ≤ runX d t ∧ runX d t ≤ 2 := by
  have h : 0 ≤ 2-R d := by linarith [(interval j).2]
  unfold runX lerp
  constructor <;> linarith [mul_nonneg h t.2.1,mul_nonneg h (sub_nonneg.mpr t.2.2)]

lemma yrange (t : I) : 0 ≤ rise t ∧ rise t ≤ 1 :=
  ⟨mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2),
    (mul_le_of_le_one_right t.2.1 (sub_le_self _ t.2.1)).trans t.2.2⟩

lemma positive_rise {t : I} (h : (t:ℝ) ≠ 0) (k : (t:ℝ) ≠ 1) : 0 < rise t :=
  mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm h)) (sub_pos.mpr (lt_of_le_of_ne t.2.2 k))

include j in
lemma bow_in (t : I) : bow d e i t ∈ patch i := by
  refine ⟨?_,?_⟩
  · change 0 ≤ s i * (s i * rise t)
    rw [←mul_assoc,ss,one_mul];exact (yrange t).1
  by_cases l : (t:ℝ) = 0
  · right
    rw [show t = 0 from Subtype.ext l]
    obtain ⟨h,k⟩ := interval j
    cases e <;> simp [Cuff.Thin,bow,s,runX] <;> constructor <;> linarith
  by_cases r : (t:ℝ) = 1
  · rw [show t = 1 from Subtype.ext r]
    left;right
    cases e <;> norm_num [Cuff.Wide,bow,s,runX]
  exact .inl (.inl (mul_ne_zero (nz i) (positive_rise l r).ne'))

lemma bow_start (H : Controlled d a) :
    a.q (bow d e i 0) = (atEnd j e).val := by
  obtain ⟨ρ,_,_,h⟩ := H.2
  obtain ⟨l,r⟩ := interval j
  simp only [bow,rise,runX,lerp0,show ((0:I):ℝ) = 0 from rfl,zero_mul,mul_zero]
  rw [h _ _ (by cases e <;> simp [s]),stretch,reduce,tz,mul_zero,
    fixed (show s e * R d ∈ Icc (-1:ℝ) 1 by
      cases e <;> simp [s] <;> constructor <;> linarith)]
  cases e <;> simp [s,R,atEnd,Fusion.start,Fusion.stop,Fusion.line]
  ring

def arch (H : Controlled d a) : Path (atEnd j e) (tip a e) where
  toFun t := ⟨a.q (bow d e i t),(a.links _).mpr (bow_in j e i t).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply a.emb.continuous.comp
    unfold bow runX rise lerp
    fun_prop
  source' := Subtype.ext (bow_start j a e i H)
  target' := Subtype.ext (by rw [tip_eq];simp [bow,runX,rise,mul_comm])

theorem arch_in (H : Controlled d a) : Within a i (arch j a e i H) :=
  fun t => ⟨bow d e i t,bow_in j e i t,rfl⟩

def bigon {X : Type} [TopologicalSpace X] {x y z : X} (u : Path x y)
    (v : Path y z) (w : Path x z) := u.trans (v.trans w.symm)

def smallLoop (H : Controlled d a) :=
  bigon (arch j a e false H) (Path.refl _) (arch j a e true H)

theorem smallLoop_eq (H : Controlled d a) (l : Path (atEnd j e) a.centre)
    (hl : ∀ i, Within a i l) :
    along (route l) (around a e) = loop (smallLoop j a e H) := by
  rw [wings]
  have eq (i : Bool) : route (wing a e i l) = route (arch j a e i H) :=
    unique a i (wing_in a e i l (hl i)) (arch_in j a e i H)
  have iden : route (Path.refl (tip a e)) = 𝟙 _ := rfl
  unfold smallLoop bigon loop
  simp only [route_trans,route_symm,eq,iden,Category.id_comp]

end BK.Geo.Split.Ends
