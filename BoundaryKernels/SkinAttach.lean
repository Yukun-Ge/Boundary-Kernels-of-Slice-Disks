import BoundaryKernels.SkinPeak

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {K : Type} [TopologicalSpace K]
def OpenArc (e : C(J,K)) := e '' {z | |z.val| < 1}

lemma jb (z : J) : |z.val| ≤ 1 := abs_le.mpr z.property

structure Foot (K : Type) [TopologicalSpace K] where
  e : C(J,K)
  inj : Injective e
  r : C(K,ℝ)
  value : ∀ z, r (e z) = |z.val|
  rest : ∀ x, x ∉ range e → r x = 1

theorem extend [T2Space K] [CompactSpace K] (e : C(J,K)) (i : Injective e)
    (o : IsOpen (OpenArc e)) :
    ∃ f : Foot K, f.e = e := by
  let R := (OpenArc e)ᶜ
  letI : CompactSpace R := isCompact_iff_compactSpace.mp o.isClosed_compl.isCompact
  let v : C(↥R,K) := ⟨Subtype.val, continuous_subtype_val⟩
  let z : C(J,ℝ) := ⟨fun x => |x.val|,by fun_prop⟩
  let t : C(↥R,ℝ) := ContinuousMap.const _ 1
  have cover : Covered e v := by
    intro x
    by_cases h : x ∈ OpenArc e
    · obtain ⟨j,_,rfl⟩ := h
      exact .inl ⟨_,rfl⟩
    exact .inr ⟨⟨x,h⟩,rfl⟩
  have s : Surjective (paste e v) := by
    intro x
    rcases cover x with ⟨j,rfl⟩|⟨y,rfl⟩
    · exact ⟨.inl j,rfl⟩
    exact ⟨.inr y,rfl⟩
  have b : ∀ x y, e x = v y → z x = t y := by
    intro x y k
    exact (jb x).eq_or_lt.resolve_right (fun g => y.property ⟨x,g,k⟩)
  have a : FactorsThrough (paste z t) (paste e v) := by
    rintro (x|x) (y|y) h
    · exact congrArg z (i h)
    · exact b _ _ h
    · exact (b _ _ h.symm).symm
    exact rfl
  let q := (paste e v).continuous.isClosedMap.isQuotientMap (paste e v).continuous s
  let r := q.lift _ a
  have k : ∀ p, r (paste e v p) = paste z t p := fun p => DFunLike.congr_fun (q.lift_comp _ a) p
  refine ⟨⟨e,i,r,fun x => k (.inl x),?_⟩,rfl⟩
  intro x hx
  rcases cover x with ⟨w,rfl⟩|⟨w,rfl⟩
  · exact (hx ⟨w,rfl⟩).elim
  exact k (.inr w)

namespace Foot
variable (d : Foot K)
lemma bound (x : K) : 0 ≤ d.r x ∧ d.r x ≤ 1 := by
  by_cases h : x ∈ range d.e
  · obtain ⟨z,rfl⟩ := h
    rw [d.value];exact ⟨abs_nonneg _,jb _⟩
  rw [d.rest _ h];norm_num

def base : C(K × I,K × I) where
  toFun p := (p.1,⟨(p.2:ℝ)*(1+d.r p.1)/2,by
    obtain ⟨a,b⟩ := d.bound p.1
    constructor <;> nlinarith [p.2.2.1,p.2.2.2]⟩)
  continuous_toFun := by fun_prop

def foot (p : Strip) : J := ⟨xof p.1.val p.2,by
  have h := down (x:=p.1.val) p.2.2.1
  apply abs_le.mp
  linarith [h.2.2.1,h.2.2.2.1,max_le (jb p.1) p.2.2.2]⟩
def top (p : Strip) := (1+max |p.1.val| (p.2:ℝ))/2
def peak : C(Strip,K × I) where
  toFun p := (d.e (foot p),⟨top p,by
    unfold top
    constructor <;> linarith [p.2.2.1,max_le (jb p.1) p.2.2.2,le_max_right |p.1.val| (p.2:ℝ)]⟩)
  continuous_toFun := by unfold foot xof clamp top;fun_prop

lemma high (p : Strip) : 2*top p = 1+|(foot p).val| + yof p.1.val p.2 := by
  unfold foot top
  dsimp only
  linarith [(down (x:=p.1.val) p.2.2.1).2.2.1]

lemma base_inj : Injective d.base := by
  rintro ⟨x,t⟩ ⟨z,u⟩ h
  have j : x = z := congrArg Prod.fst h
  subst z
  have b : (t:ℝ)*(1+d.r x)/2 = (u:ℝ)*(1+d.r x)/2 := congrArg (fun p => (p.2:ℝ)) h
  have w : 0 < 1+d.r x := by linarith [(d.bound x).1]
  exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ w.ne' (by linarith :
    (t:ℝ)*(1+d.r x) = (u:ℝ)*(1+d.r x))))

lemma peak_inj : Injective d.peak := by
  intro p q k
  have a : foot p = foot q := d.inj (congrArg Prod.fst k)
  have e : top p = top q := congrArg (fun p => (p.2:ℝ)) k
  have f : yof p.1.val p.2 = yof q.1.val q.2 := by
    have y := high p
    rw [a,e] at y
    linarith [high q]
  have b : xof p.1.val p.2 = xof q.1.val q.2 := congrArg Subtype.val a
  have h := down (x:=p.1.val) p.2.2.1
  have j := down (x:=q.1.val) q.2.2.1
  rw [b,f] at h
  exact Prod.ext (Subtype.ext (h.1.symm.trans j.1)) (Subtype.ext (h.2.1.symm.trans j.2.1))
end Foot

end BK.Geo.Skin
