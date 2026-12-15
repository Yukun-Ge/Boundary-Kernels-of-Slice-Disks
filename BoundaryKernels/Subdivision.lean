import BoundaryKernels.Paths

/-!
Subdivision of a path and of a homotopy in a two-set open cover.
The local weights may be noncommutative. The chosen primitives need
no continuity. The multiplication law and independence of the chosen
primitives are consequences of subdivision, with no mesh fixed in advance.
-/
noncomputable section
open scoped unitInterval
open Set
namespace BK.Geo.Grid
variable {X F : Type} [TopologicalSpace X] [Group F]

def line (a b : I) : C(I,I) where
  toFun t := ⟨(σ t : ℝ) * a + (t : ℝ) * b,
    show (σ t : ℝ) • (a : ℝ) + (t : ℝ) • (b : ℝ) ∈ I from
      convex_Icc _ _ a.2 b.2 (σ t).2.1 t.2.1 (by simp)⟩
  continuous_toFun := by fun_prop

theorem linear (a b t : I) : (line a b t : ℝ) = (1 - (t : ℝ)) * a + (t : ℝ) * b := rfl

@[simp] theorem at0 (a b : I) : line a b 0 = a := Subtype.ext (by simp [linear])
@[simp] theorem at1 (a b : I) : line a b 1 = b := Subtype.ext (by simp [linear])
@[simp] theorem whole (t : I) : line 0 1 t = t := Subtype.ext (by simp [linear])
@[simp] theorem at_same (a t : I) : line a a t = a := Subtype.ext (by rw [linear]; ring)

theorem mono {a b : I} (h : a ≤ b) : Monotone (line a b) := by
  intro s t hst
  change (s : ℝ) ≤ t at hst
  change (a : ℝ) ≤ b at h
  apply Subtype.coe_le_coe.mp
  rw [linear, linear]
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

theorem between {a b : I} (h : a ≤ b) (t : I) : line a b t ∈ Icc a b := by
  constructor
  · simpa only [at0] using mono h (show (0 : I) ≤ t from t.2.1)
  · simpa only [at1] using mono h (show t ≤ (1 : I) from t.2.2)

def part (p : C(I,X)) (a b : I) := p.comp (line a b)

@[simp] theorem part_apply (p : C(I,X)) (a b t : I) : part p a b t = p (line a b t) := rfl

theorem nested (p : C(I,X)) (a b s t : I) :
    part (part p a b) s t = part p (line a b s) (line a b t) := by
  ext r
  simp only [part_apply]
  apply congrArg p
  apply Subtype.ext
  simp only [linear]
  ring

@[simp] theorem part_all (p : C(I,X)) : part p 0 1 = p := by ext t; simp
@[simp] theorem part_point (p : C(I,X)) (a : I) :
    part p a a = ContinuousMap.const I (p a) := by ext t; simp

def row (H : C(I × I,X)) (s : I) : C(I,X) := ⟨fun t => H (s,t),by fun_prop⟩
def col (H : C(I × I,X)) (t : I) : C(I,X) := ⟨fun s => H (s,t),by fun_prop⟩

structure Cover (X : Type) [TopologicalSpace X] where
  patch : Bool → Set X
  opened : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i

def Cover.small (D : Cover X) (p : C(I,X)) (a b : I) : Prop :=
  ∃ i, ∀ t ∈ Icc a b, p t ∈ D.patch i

theorem Cover.small.sub {D : Cover X} {p : C(I,X)} {a b x y : I} (s : D.small p a b)
    (hx : a ≤ x) (hy : y ≤ b) : D.small p x y := by
  obtain ⟨i,h⟩ := s
  exact ⟨i,fun t ht => h t ⟨hx.trans ht.1,ht.2.trans hy⟩⟩

theorem Cover.chain (D : Cover X) (p : C(I,X)) (R : I → I → Prop)
    (pt : R 0 0) (step : ∀ a b, a ≤ b → D.small p a b → R 0 a → R 0 b) :
    R 0 1 := by
  obtain ⟨t,h0,ht,⟨n,hn⟩,h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p ⁻¹' D.patch i) (fun i => (D.opened i).preimage p.continuous)
    (fun x _ => mem_iUnion.mpr (D.covers (p x)))
  have aux (k : ℕ) : R 0 (t k) := by
    induction k with
    | zero => rwa [h0]
    | succ k ih =>
      obtain ⟨i,hi⟩ := h k
      exact step _ _ (ht (Nat.le_succ k)) ⟨i,fun _ hm => hi hm⟩ ih
  rw [← hn n le_rfl]
  exact aux n

/-- Only subdivisions lying entirely inside one patch use local multiplication. -/
structure Weight (D : Cover X) (F : Type) [Group F] where
  val : C(I,X) → F
  point : ∀ x, val (ContinuousMap.const I x) = 1
  split : ∀ (p : C(I,X)) (a b c : I), a ≤ b → b ≤ c → D.small p a c →
    val (part p a b) * val (part p b c) = val (part p a c)
  flat : ∀ H : C(I × I,X), (∃ i, ∀ st, H st ∈ D.patch i) →
    val (row H 0) * val (col H 1) = val (col H 0) * val (row H 1)

namespace Weight
variable {D : Cover X} (w : Weight D F) (p : C(I,X))

def Prim (a b : I) (u : I → F) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → D.small p x y → u x * w.val (part p x y) = u y

theorem local_prim (a b : I) (hs : D.small p a b) : ∃ u, w.Prim p a b u := by
  refine ⟨fun t => w.val (part p a t), ?_⟩
  intro x y hax hxy hyb _
  exact w.split p a x y hax hxy (hs.sub le_rfl hyb)

theorem join {a b c : I} (u v : I → F) (hu : w.Prim p a b u) (hv : w.Prim p b c v) :
    ∃ z, w.Prim p a c z := by
  let z (t : I) := if t ≤ b then u t else u b * (v b)⁻¹ * v t
  have left (t : I) (h : t ≤ b) : z t = u t := if_pos h
  have right (t : I) (h : b ≤ t) : z t = u b * (v b)⁻¹ * v t := by
    rcases h.eq_or_lt with rfl|hlt
    · rw [left _ le_rfl,inv_mul_cancel_right]
    · exact if_neg (not_le.mpr hlt)
  have back (x y : I) (hx : b ≤ x) (hxy : x ≤ y) (hy : y ≤ c) (s : D.small p x y) :
      z x * w.val (part p x y) = z y := by
    rw [right _ hx,right _ (hx.trans hxy),mul_assoc,hv x y hx hxy hy s]
  refine ⟨z,?_⟩
  intro x y hx hxy hy s
  rcases le_total b x with l|l
  · exact back _ _ l hxy hy s
  rcases le_total y b with r|r
  · rw [left _ l,left _ r,hu _ _ hx hxy r s]
  rw [← w.split p x b y l r s,← mul_assoc]
  have e : z x * w.val (part p x b) = z b := by
    rw [left _ l,left _ le_rfl,hu _ _ hx l le_rfl (s.sub le_rfl r)]
  rw [e]
  exact back _ _ le_rfl r hy (s.sub l le_rfl)

theorem exists_prim : ∃ u, w.Prim p 0 1 u := by
  apply D.chain p (fun a b => ∃ u, w.Prim p a b u)
  · obtain ⟨i,hi⟩ := D.covers (p 0)
    apply w.local_prim p
    refine ⟨i,fun t ht => ?_⟩
    rwa [le_antisymm ht.2 ht.1]
  · rintro a b _ hs ⟨u,hu⟩
    obtain ⟨v,hv⟩ := w.local_prim p _ _ hs
    exact w.join p u v hu hv

def run (a b : I) : F :=
  let u := (w.exists_prim p).choose
  (u a)⁻¹ * u b

@[simp] theorem run_self (a : I) : w.run p a a = 1 := inv_mul_cancel _

theorem add (a b c : I) : w.run p a b * w.run p b c = w.run p a c := by
  unfold run
  simp only [mul_assoc,mul_inv_cancel_left]

theorem single {a b : I} (h : a ≤ b) (s : D.small p a b) :
    w.run p a b = w.val (part p a b) := by
  exact inv_mul_eq_iff_eq_mul.mpr ((w.exists_prim p).choose_spec _ _ a.2.1 h b.2.2 s).symm


def total (p : C(I,X)) : F := w.run p 0 1

theorem one_patch (hs : ∃ i, ∀ t, p t ∈ D.patch i) : w.total p = w.val p := by
  obtain ⟨i,h⟩ := hs
  rw [total,w.single p zero_le_one ⟨i,fun t _ => h t⟩,part_all]

@[simp] theorem const (x : X) : w.total (ContinuousMap.const I x) = 1 := by
  obtain ⟨i,h⟩ := D.covers x
  rw [w.one_patch _ ⟨i,fun _ => h⟩, w.point]

theorem restrict {a b : I} (hab : a ≤ b) : w.total (part p a b) = w.run p a b := by
  have H : w.run (part p a b) 0 1 = w.run p (line a b 0) (line a b 1) := by
    apply D.chain (part p a b)
      (fun s t => w.run (part p a b) s t = w.run p (line a b s) (line a b t))
    · simp
    intro s t hst hs ih
    have hs' : D.small p (line a b s) (line a b t) := by
      obtain ⟨i,hi⟩ := hs
      refine ⟨i,fun x hx => ?_⟩
      have hh := intermediate_value_univ (0 : I) 1 ((line a b).comp (line s t)).continuous
      simp only [ContinuousMap.comp_apply,at0,at1] at hh
      obtain ⟨r,rfl⟩ := hh hx
      exact hi _ (between hst r)
    rw [← w.add (part p a b) 0 s t,← w.add p _ (line a b s) (line a b t),ih,
      w.single _ hst hs,w.single _ (mono hab hst) hs',nested]
  simpa only [total,at0,at1] using H

def half : I := ⟨1/2,by constructor <;> norm_num⟩

theorem left {x y z : X} (u : Path x y) (v : Path y z) :
    part (u.trans v).toContinuousMap 0 half = u.toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  change (u.trans v) (line 0 half t) = u t
  have h : (line 0 half t : ℝ) = (t : ℝ)/2 := by rw [linear]; simp [half]; ring
  rw [Path.trans_apply,dif_pos (by rw [h]; linarith [t.2.2])]
  apply congrArg u
  apply Subtype.ext
  change 2 * (line 0 half t : ℝ) = (t : ℝ)
  rw [h]; ring

theorem right {x y z : X} (u : Path x y) (v : Path y z) :
    part (u.trans v).toContinuousMap half 1 = v.toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  change (u.trans v) (line half 1 t) = v t
  have h : (line half 1 t : ℝ) = ((t : ℝ)+1)/2 := by rw [linear]; simp [half]; ring
  rw [Path.trans_apply]
  split_ifs with e
  · have h0 : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
    have h1 : ∀ a : I, (a : ℝ) = 2 * (line half 1 t : ℝ) → a = 1 := by
      intro a ha
      apply Subtype.ext
      change (a : ℝ) = 1
      rw [ha,h,h0]; norm_num
    rw [show v t = u 1 by rw [h0,v.source,u.target]]
    apply congrArg u
    exact h1 _ rfl
  · apply congrArg v
    apply Subtype.ext
    change 2 * (line half 1 t : ℝ) - 1 = (t : ℝ)
    rw [h]; ring

theorem trans {x y z : X} (u : Path x y) (v : Path y z) :
    w.total (u.trans v).toContinuousMap = w.total u.toContinuousMap * w.total v.toContinuousMap := by
  rw [← left u v,← right u v,w.restrict _ (show (0 : I) ≤ half from half.2.1),
    w.restrict _ (show half ≤ (1 : I) from half.2.2),w.add]
  rfl
end Weight
end BK.Geo.Grid

