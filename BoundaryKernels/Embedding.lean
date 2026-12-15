import BoundaryKernels.Presentation
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
A model for Lemma 2.2(i), different from the finite-interval proof.
Take sequences at +∞ modulo eventual equality. The meridian shifts the
index by one, so each new entry is computed solely from earlier entries.
No residual finiteness hypothesis and no compact Lie theory are used.
-/
namespace BK.Delay
open Filter
variable {C G : Type}

abbrev Seq (G : Type) := Germ (atTop : Filter ℤ) G
abbrev Z := Multiplicative ℤ

theorem shift_tendsto (k : ℤ) : Tendsto (fun i : ℤ => i-k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop (b + k)).mono (fun i hi => by omega)

def move (k : ℤ) (s : Seq G) : Seq G :=
  s.compTendsto _ (shift_tendsto k)

lemma move_move (k l : ℤ) (s : Seq G) :
    move k (move l s) = move (k + l) s := by
  refine Germ.inductionOn s ?_
  intro f
  change Germ.ofFun (l := (atTop : Filter ℤ)) (fun i => f (i-k-l)) =
    Germ.ofFun (fun i => f (i-(k+l)))
  simp only [sub_sub]

lemma move_zero (s : Seq G) : move 0 s = s := by
  refine Germ.inductionOn s ?_
  intro f
  change Germ.ofFun (l := (atTop : Filter ℤ)) (fun i => f (i-0)) = Germ.ofFun f
  simp

variable [Group G]

def autom (k : ℤ) : MulAut (Seq G) where
  toFun := move k
  invFun := move (-k)
  left_inv a := by rw [move_move, neg_add_cancel, move_zero]
  right_inv a := by rw [move_move, add_neg_cancel, move_zero]
  map_mul' a b := by
    refine Germ.inductionOn₂ a b ?_
    intros
    rfl

def action (G : Type) [Group G] : Z →* MulAut (Seq G) where
  toFun k := autom k.toAdd
  map_one' := by ext a; exact move_zero a
  map_mul' a b := by ext s; exact (move_move a.toAdd b.toAdd s).symm

abbrev Model (G : Type) [Group G] := Seq G ⋊[action G] Z

def into (e : G →* Z) : G →* Model G where
  toFun g := ⟨Germ.const g, e g⟩
  map_one' := by apply SemidirectProduct.ext; · rfl
                 exact map_one e
  map_mul' a b := by apply SemidirectProduct.ext; · rfl
                     exact map_mul e a b

lemma into_injective (e : G →* Z) : Function.Injective (into e) := by
  intro a b h
  exact Germ.const_inj (l := (atTop : Filter ℤ)) |>.mp
    (congrArg SemidirectProduct.left h)

def seqHom : (ℤ → G) →* Model G :=
  SemidirectProduct.inl.comp (Germ.coeMulHom atTop)

lemma seq_congr (a b : ℤ → G) (h : a =ᶠ[atTop] b) :
    seqHom a = seqHom b := congrArg SemidirectProduct.inl (Germ.coe_eq.mpr h)

def act (g : G) (d : ℤ) (s : ℤ → G) (n : ℤ) : G := g * s (n-d) * g⁻¹

lemma conjugate (e : G →* Z) (g : G) (a : ℤ → G) :
    into e g * seqHom a * (into e g)⁻¹ = seqHom (act g (e g).toAdd a) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · change Germ.ofFun (l := (atTop : Filter ℤ)) (fun n => g * a (n - (e g).toAdd)) =
      Germ.ofFun (fun n => act g (e g).toAdd a n * g)
    simp only [act, inv_mul_cancel_right]
  · change e g * 1 = 1 * e g
    simp

def delayed (m : G) (a : ℤ → G) (k : ℕ) : ℤ → G :=
  act (m^(k+1)) ((k : ℤ)+1) a

lemma translate (e : G →* Z) (m : G) (em : e m = Multiplicative.ofAdd (1:ℤ))
    (a : ℤ → G) (k : ℕ) :
    tr (into e m) (seqHom a * into e m) k = seqHom (delayed m a k) := by
  rw [tr, mul_inv_cancel_right, ← map_pow, conjugate, map_pow, em]
  simp [delayed]

def signal (w : Word C) (c : C → G) (m : G) (a : ℤ → G) : ℤ → G :=
  w.eval (fun i _ => c i) (delayed m a)

lemma read_band (w : Word C) (c : C → G) (m : G) (e : G →* Z)
    (em : e m = Multiplicative.ofAdd (1:ℤ)) (ec : ∀ i, e (c i) = 1) (a : ℤ → G) :
    band w (fun i => into e (c i)) (into e m) (seqHom a * into e m) =
      seqHom (signal w c m a) := by
  have he : (fun i => into e (c i)) = (fun i => seqHom (fun _ : ℤ => c i)) := by
    funext i
    apply SemidirectProduct.ext
    · rfl
    · exact ec i
  unfold band signal
  rw [Word.map_eval, he]
  exact congrArg (fun t => Word.eval (fun i => seqHom (fun _ : ℤ => c i)) t w)
    (funext (translate e m em a))


variable (w : Word C) (c : C → G) (m : G)

/-- The value W(i) depends only on entries strictly before i. -/
lemma causal (a b : ℤ → G) (i : ℤ) (he : ∀ j < i, a j = b j) :
    signal w c m a i = signal w c m b i := by
  induction w with
  | coeff _ | one => rfl
  | var k =>
    change act _ _ a i = act _ _ b i
    unfold act
    rw [he _ (by omega)]
  | mul _ _ f g => exact congrArg₂ (· * ·) f g
  | inv _ f => exact congrArg Inv.inv f

/-- Recursion with an arbitrary initial entry. Negative times use the same entry as zero. -/
def build (n : ℕ) : G :=
  let prior := fun i : ℤ =>
    if _ : i.toNat < n then build i.toNat else (1 : G)
  signal w c m prior n * (m * signal w c m prior ((n : ℤ)-1) * m⁻¹)⁻¹
termination_by n

def stream (i : ℤ) : G := build w c m i.toNat

theorem recurrence (i : ℤ) (hi : 1 ≤ i) :
    stream w c m i = signal w c m (stream w c m) i *
      (act m 1 (signal w c m (stream w c m)) i)⁻¹ := by
  let prior := fun j : ℤ => if _ : j.toNat < i.toNat then build w c m j.toNat else 1
  have hp : ∀ j < i, prior j = stream w c m j := by
    intro j hj
    dsimp [prior, stream]
    rw [if_pos (by omega : j.toNat < i.toNat)]
  change build w c m i.toNat = _
  rw [build]
  change signal w c m prior i.toNat *
    (m * signal w c m prior ((i.toNat : ℤ)-1) * m⁻¹)⁻¹ = _
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ i), causal w c m _ _ i hp,
    causal w c m prior (stream w c m) (i-1) (fun j hj => hp j (by omega))]
  rfl

theorem model_solution (e : G →* Z)
    (em : e m = Multiplicative.ofAdd (1:ℤ)) (ec : ∀ i, e (c i) = 1) :
    ∃ X : Model G, rel w (fun i => into e (c i)) (into e m) X = 1 := by
  let a := stream w c m
  let b := signal w c m a
  have h : seqHom a = seqHom b * (seqHom (act m 1 b))⁻¹ := by
    rw [← map_inv, ← map_mul]
    exact seq_congr _ _ ((eventually_ge_atTop (1:ℤ)).mono (recurrence w c m))
  refine ⟨seqHom a * into e m, ?_⟩
  rw [rel, read_band w c m e em ec]
  change seqHom a * into e m * seqHom b * (into e m)⁻¹ * (seqHom b)⁻¹ = 1
  rw [mul_assoc (seqHom a), mul_assoc (seqHom a), conjugate, em]
  change seqHom a * seqHom (act m 1 b) * (seqHom b)⁻¹ = 1
  rw [h, inv_mul_cancel_right, mul_inv_cancel]

end BK.Delay

namespace BK.Attach
variable {C G B : Type} [Group G] [Group B]
variable (w : Word C) (c : C → G) (m : G)

/-- Lemma 2.2(i). This proves injectivity for all finite words on positive
translates and exponent-zero coefficients, with no hypothesis on residual finiteness. -/
theorem injective (e : G →* Multiplicative ℤ)
    (em : e m = Multiplicative.ofAdd (1:ℤ)) (ec : ∀ i, e (c i) = 1) :
    Function.Injective (j w c m) := by
  obtain ⟨f,hf⟩ := (extends_iff w c m (Delay.into e)).mpr (Delay.model_solution w c m e em ec)
  intro a b hab
  apply Delay.into_injective e
  rw [← hf]
  exact congrArg f hab

/-- The boundary map need not be onto for the kernel identity. -/
theorem kernel (e : G →* Multiplicative ℤ)
    (em : e m = Multiplicative.ofAdd (1:ℤ)) (ec : ∀ i, e (c i) = 1)
    (i : B →* G) :
    ((j w c m).comp i).ker = i.ker := by
  ext b
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply,
    ← map_one (j w c m), (injective w c m e em ec).eq_iff]

end BK.Attach
