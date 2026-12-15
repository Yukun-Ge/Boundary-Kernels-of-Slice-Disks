import BoundaryKernels.SkinRadial
import BoundaryKernels.SkinAttach

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

/- Mark a prescribed subinterval of one edge of the disk. -/
def squeeze (u : ℝ) (x : D) : D := (x.1,u*x.2)
lemma squeeze_ne {u : ℝ} (p : 0 < u) (x : Rim) : squeeze u x.val ≠ 0 := by
  intro e
  have a : u*x.val.2 = 0 := congrArg Prod.snd e
  have b : x.val.1 = 0 := congrArg Prod.fst e
  exact unit_ne x (Prod.ext b ((mul_eq_zero.mp a).resolve_left p.ne'))
def twist {u : ℝ} (p : 0 < u) : C(Rim,Rim) where
  toFun x := normed _ (squeeze_ne p x)
  continuous_toFun := by
    have a : Continuous (fun x : Rim => squeeze u x.val) := by unfold squeeze;fun_prop
    exact ((a.norm.inv₀ fun x => norm_ne_zero_iff.mpr (squeeze_ne p x)).smul a).subtype_mk _
lemma twist_back {u v : ℝ} (p : 0 < u) (q : 0 < v) (e : v*u = 1) (x : Rim) :
    twist q (twist p x) = x := by
  let r := ‖squeeze u x.val‖⁻¹
  have h : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (squeeze_ne p x))
  have k : squeeze v (twist p x).val = r • x.val := by
    change squeeze v (r • squeeze u x.val) = _
    apply Prod.ext
    · rfl
    change v*(r*(u*x.val.2)) = r*x.val.2
    linear_combination r*x.val.2*e
  apply Subtype.ext
  change ‖squeeze v (twist p x).val‖⁻¹ • squeeze v (twist p x).val = _
  rw [k,norm_smul_of_nonneg h.le,unit,mul_one,inv_smul_smul₀ h.ne']

def turn {u : ℝ} (p : 0 < u) : C(Rim × I,Disc) :=
  ⟨fun x => radial (twist p x.1,x.2),by fun_prop⟩
lemma rotation {u : ℝ} (p : 0 < u) :
    ∃ h : C(Disc,Disc), Bijective h ∧ (∀ x, ‖(h x).val‖ = ‖x.val‖) ∧
      (∀ x, h (bd x) = bd (twist p x)) := by
  have b : Bijective (twist p) :=
    ⟨LeftInverse.injective (twist_back p (inv_pos.mpr p) (inv_mul_cancel₀ p.ne')),
     RightInverse.surjective (twist_back (inv_pos.mpr p) p (mul_inv_cancel₀ p.ne'))⟩
  have a : ∀ x y, radial x = radial y ↔ turn p x = turn p y := by
    intro x y
    change _ ↔ radial (twist p x.1,x.2) = radial (twist p y.1,y.2)
    rw [radial_eq,radial_eq]
    simp only [b.1.eq_iff]
  obtain ⟨h,i,t⟩ := descend _ _ radial_onto a
  refine ⟨h,⟨i,?_⟩,?_,?_⟩
  · intro x
    obtain ⟨⟨r,s⟩,rfl⟩ := radial_onto x
    obtain ⟨v,rfl⟩ := b.2 r
    exact ⟨_,t (v,s)⟩
  · intro x
    obtain ⟨r,rfl⟩ := radial_onto x
    rw [t,radial_norm]
    exact radial_norm (twist p r.1,r.2)
  intro x
  rw [←radial_end,t];exact radial_end _

def rectMap : C(Strip,Disc) where
  toFun p := ⟨(2*(p.2:ℝ)-1,p.1.val),(inside _).mpr (by
    rw [square];exact max_le (abs_le.mpr ⟨by dsimp;linarith [p.2.2.1],by dsimp;linarith [p.2.2.2]⟩) (jb p.1))⟩
  continuous_toFun := by fun_prop

lemma rect_bij : Bijective rectMap := by
  constructor
  · intro p q k
    have h : (2*(p.2:ℝ)-1,p.1.val) = (2*(q.2:ℝ)-1,q.1.val) := congrArg Subtype.val k
    obtain ⟨a,b⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext b) (Subtype.ext (by linarith))
  intro x
  have h := small x
  rw [square,max_le_iff,abs_le,abs_le] at h
  refine ⟨(⟨x.val.2,h.2⟩,⟨(x.val.1+1)/2,by constructor <;> linarith [h.1.1,h.1.2]⟩),
    Subtype.ext (Prod.ext ?_ rfl)⟩
  change 2*((x.val.1+1)/2)-1 = x.val.1
  ring

lemma rect_bd (p : Strip) : ‖(rectMap p).val‖ = 1 ↔
    p.2 = 0 ∨ |p.1.val| = 1 ∨ p.2 = 1 := by
  rw [square]
  change max |2*(p.2:ℝ)-1| |p.1.val| = 1 ↔ _
  constructor
  · intro e
    rcases max_choice |2*(p.2:ℝ)-1| |p.1.val| with k|k
    · rw [k,abs_eq (by norm_num : (0:ℝ) ≤ 1)] at e
      rcases e with e|e
      · exact .inr (.inr (Subtype.ext (show (p.2:ℝ) = 1 by linarith)))
      exact .inl (Subtype.ext (show (p.2:ℝ) = 0 by linarith))
    exact .inr (.inl (k.symm.trans e))
  rintro (u|u|u)
  · rw [u];norm_num [max_eq_left (jb p.1)]
  · rw [u];exact max_eq_right (abs_le.mpr ⟨by linarith [p.2.2.1],by linarith [p.2.2.2]⟩)
  rw [u];norm_num [max_eq_left (jb p.1)]

def leftPoint {u : ℝ} (p : 0 < u) (b : u ≤ 1) (z : J) : Rim :=
  ⟨(-1,u*z.val),(edge _).mpr (by
    have h : |u*z.val| ≤ 1 := by
      rw [abs_mul,abs_of_pos p]
      exact (mul_le_of_le_one_right p.le (jb z)).trans b
    rw [square];change max |(-1:ℝ)| |u*z.val| = 1
    rw [abs_neg,abs_one,max_eq_left h])⟩

theorem markDisk {u : ℝ} (p : 0 < u) (b : u ≤ 1) :
    ∃ f : C(Strip,Disc), Bijective f ∧ (∀ z, f (z,0) = bd (leftPoint p b z)) ∧
      ∀ x, ‖(f x).val‖ = 1 ↔ x.2 = 0 ∨ |x.1.val| = 1 ∨ x.2 = 1 := by
  obtain ⟨h,i,n,t⟩ := rotation p
  refine ⟨h.comp rectMap,i.comp rect_bij,fun z => ?_,fun x => by change ‖(h (rectMap x)).val‖ = 1 ↔ _;rw [n,rect_bd]⟩
  let r : Rim := ⟨(rectMap (z,0)).val,(edge _).mpr ((rect_bd _).mpr (.inl rfl))⟩
  change h (bd r) = _
  rw [t]
  apply congrArg bd
  have k : squeeze u r.val = (leftPoint p b z).val := by
    change (2*(0:ℝ)-1,u*z.val) = (-1,u*z.val)
    norm_num
  apply Subtype.ext
  change ‖squeeze u r.val‖⁻¹ • squeeze u r.val = _
  rw [k,unit,inv_one,one_smul]

end BK.Geo.Skin
