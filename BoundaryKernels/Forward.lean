import BoundaryKernels.Roots
import Mathlib.Tactic.Group

/-!
The forward recursion in Lemma 2.2(ii). The unknown that is solved for
is a(n+1+r), including r = 0. The last exponent d is separate and
the preceding exponents c(0),...,c(r-1) may vanish.
-/
namespace BK.Forward
variable {G H : Type} [Group G] [Group H]

def blocks (c : ℕ → ℤ) (z : ℕ → G) : ℕ → G
  | 0 => 1
  | j+1 => blocks c z j * (z j) ^ (c j)

theorem map_blocks (f : G →* H) (c : ℕ → ℤ) (z : ℕ → G) (r : ℕ) :
    f (blocks c z r) = blocks c (fun i => f (z i)) r := by
  induction r with
  | zero => exact map_one f
  | succ j ih => rw [blocks,blocks,map_mul,map_zpow,ih]

variable (c : ℕ → ℤ) (m b : G) (r : ℕ) (d : ℤ)

def val (m : G) (a : ℤ → G) (j : ℕ) (n : ℤ) : G :=
  m ^ j * a (n + j) * (m ^ j)⁻¹

def lo (a : ℤ → G) (n : ℤ) : G := blocks c (fun j => val m a j n) r
def readW (a : ℤ → G) (n : ℤ) : G := lo c m r a n * (val m a r n) ^ d * b

/-- Isolate the last block of the shifted word, keeping its left and
right factors in the original noncommutative order. -/
def target (a : ℤ → G) (n : ℤ) : G :=
  (lo c m r a (n+1))⁻¹ *
    (m⁻¹ * ((a n)⁻¹ * readW c m b r d a n) * m) * b⁻¹

lemma low_causal (f g : ℤ → G) (n : ℤ) (h : ∀ j < n + r, f j = g j) :
    lo c m r f n = lo c m r g n := by
  unfold lo
  induction r with
  | zero => rfl
  | succ j ih =>
    rw [blocks, blocks, ih (fun t ht => h t (by omega))]
    unfold val
    rw [h _ (by omega : n + (j:ℤ) < n + ↑(j+1))]

lemma causal (f g : ℤ → G) (n : ℤ) (h : ∀ j < n + 1 + r, f j = g j) :
    target c m b r d f n = target c m b r d g n := by
  unfold target readW
  rw [low_causal c m r f g (n+1) h, low_causal c m r f g n (by
    intro t ht; exact h t (by omega)), h n (by omega), val, val, h (n+r) (by omega)]

variable (root : G → G)

def build (s : ℕ) : G :=
  let prior := fun i : ℤ => if _ : i.toNat < s then build i.toNat else (1:G)
  (m ^ r)⁻¹ * root (target c m b r d prior ((s : ℤ) - 1 - r)) * m ^ r
termination_by s

def stream (n : ℤ) : G := build c m b r d root n.toNat

theorem solve (hr : ∀ t, root t ^ d = t) (n : ℤ) (hn : 0 ≤ n) :
    val m (stream c m b r d root) r (n+1) ^ d =
      target c m b r d (stream c m b r d root) n := by
  let s := (n + 1 + r).toNat
  let prior := fun i : ℤ => if _ : i.toNat < s then build c m b r d root i.toNat else 1
  have hp : ∀ j < n + 1 + r, prior j = stream c m b r d root j := by
    intro j hj
    dsimp [prior, stream]
    rw [if_pos (by dsimp [s]; omega : j.toNat < s)]
  rw [← causal c m b r d prior _ n hp]
  change (m ^ r * build c m b r d root s * (m ^ r)⁻¹) ^ d = _
  rw [build]
  change (m ^ r * ((m ^ r)⁻¹ * root (target c m b r d prior ((s:ℤ)-1-r)) * m ^ r) *
    (m ^ r)⁻¹) ^ d = _
  rw [show (s:ℤ)-1-r = n by dsimp [s]; omega, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul, mul_inv_cancel_right, hr]

theorem recurrence (hr : ∀ t, root t ^ d = t) (n : ℤ) (hn : 0 ≤ n) :
    let a := stream c m b r d root
    a n * (m * readW c m b r d a (n+1) * m⁻¹) = readW c m b r d a n := by
  dsimp only
  conv_lhs =>
    rw [readW, solve c m b r d root hr n hn, target]
  group

end BK.Forward
