import BoundaryKernels.Obstruction

/-!
The algebraic square-knot model. The knot exterior and disk exterior groups,
as calculated geometrically in Sections 2 and 3.1, are inputs to this model.
Every map here is constructed from generators and relations.
-/
namespace BK.Square
variable {G H : Type} [Group G] [Group H]

def braid (a b : G) := a * b * a * (b * a * b)⁻¹

def relations : Set (FreeGroup Bool) := {braid (FreeGroup.of false) (FreeGroup.of true)}
abbrev T := PresentedGroup relations
def μ : T := PresentedGroup.of false
def ν : T := PresentedGroup.of true

theorem relation : μ * ν * μ = ν * μ * ν := by
  have h := PresentedGroup.one_of_mem
    (rels := relations) (x := braid (FreeGroup.of false) (FreeGroup.of true))
    (Set.mem_singleton _)
  rw [braid, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_mul, map_mul] at h
  exact h

def pair (a b : G) : Bool → G
  | false => a
  | true => b

def rep (a b : G) (h : a * b * a = b * a * b) : T →* G :=
  PresentedGroup.toGroup (f := pair a b) (by
    intro r hr
    have : r = braid (FreeGroup.of false) (FreeGroup.of true) := hr
    subst r
    simp only [braid, map_mul, map_inv, FreeGroup.lift.of, pair, h, mul_inv_cancel])

@[simp] theorem rep_mu (a b : G) (h : a * b * a = b * a * b) :
    rep a b h μ = a := PresentedGroup.toGroup.of _
@[simp] theorem rep_nu (a b : G) (h : a * b * a = b * a * b) :
    rep a b h ν = b := PresentedGroup.toGroup.of _

def exp : T →* Multiplicative ℤ :=
  rep (Multiplicative.ofAdd (1:ℤ)) (Multiplicative.ofAdd (1:ℤ)) rfl

def letters (a b : G) : Bool → G :=
  pair (b * a⁻¹) (a * (b * a⁻¹) * a⁻¹)

@[simp] lemma map_letters (q : G →* H) (a b : G) :
    (fun t => q (letters a b t)) = letters (q a) (q b) := by
  funext t
  cases t <;> simp [letters, pair]

def c := letters μ ν
lemma exp_m : exp μ = Multiplicative.ofAdd (1:ℤ) := by simp [exp]
lemma exp_c (i : Bool) : exp (c i) = 1 := by
  cases i <;> simp [exp, c, letters, pair]

/-- The meridional amalgam of the two summands. Choose the identification
of the reverse mirror so that its meridian maps to the same μ. -/
abbrev Boundary := Push.Amalg (mer μ) (mer μ)
def old : Boundary →* T := Push.fold (mer μ)
theorem old_onto : Function.Surjective old := Push.fold_onto _

def bracket (a b : Word Bool) : Word Bool := .mul (.mul (.mul a b) (.inv a)) (.inv b)
/-- Example 4.4 at k=1, z₁ u. -/
def linear : Word Bool := .mul (.var 0) (.coeff false)
/-- Proposition 3.3, [z₁,u][u,v]. -/
def comm : Word Bool :=
  .mul (bracket (.var 0) (.coeff false)) (bracket (.coeff false) (.coeff true))

abbrev Disk (w : Word Bool) := Attach.Out w c μ
def inc (w : Word Bool) : T →* Disk w := Attach.j w c μ
def boundary (w : Word Bool) : Boundary →* Disk w := (inc w).comp old

theorem embedding (w : Word Bool) : Function.Injective (inc w) :=
  Attach.injective w c μ exp exp_m exp_c

theorem same_kernel (w : Word Bool) : (boundary w).ker = old.ker :=
  Attach.kernel w c μ exp exp_m exp_c old

/-- The only finite inputs needed are a braid pair and failure of the equation. -/
theorem certificate (w : Word Bool) (M N : G) (h : M*N*M = N*M*N)
    (bad : ∀ X : G, rel w (letters M N) M X ≠ 1) :
    Blocked (boundary w) G := by
  apply Attach.obstruct w c μ old old_onto (rep M N h) (same_kernel w)
  simp only [c, map_letters, rep_mu, rep_nu]
  exact bad

/-- If two representations agree at μ but differ at ν, the original kernel
is genuinely nontrivial. This checks that the boundary is not just T itself. -/
theorem nontrivial_old_kernel (M N : G) (h : M*N*M = N*M*N) (hne : N ≠ M) :
    ∃ b : Boundary, old b = 1 ∧ b ≠ 1 := by
  let q := rep M N h
  let p := rep M M rfl
  let f := Push.descend (mer μ) (mer μ) q p (by
    intro a
    change q (μ ^ a.toAdd) = p (μ ^ a.toAdd)
    simp [q,p])
  let i := Push.left (mer μ) (mer μ)
  let k := Push.right (mer μ) (mer μ)
  refine ⟨i ν * (k ν)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, mul_inv_eq_one]
    rfl
  · intro he
    have hh := congrArg f he
    rw [map_mul, map_inv, map_one, mul_inv_eq_one] at hh
    change q ν = p ν at hh
    exact hne (by simpa only [q, p, rep_nu] using hh)

end BK.Square
