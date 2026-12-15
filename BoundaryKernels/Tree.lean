import BoundaryKernels.Exact

/-! A compositional certificate for the actual binary commutator word of Section 6.
Each atom uses positive u,v letters. A node records its depth, the value at Y=1,
and the list of nonidentity Y values it kills. -/
namespace BK.Square.Tree
open Triangle
def M := g23
def N := g48
def C := letters M N

def lit : List Bool → Word Bool
  | [] => .one
  | i::s => .mul (.coeff i) (lit s)

def leaf (s : List Bool) : Word Bool := .mul (.var 0) (.inv (lit s))
def conjugate (s : List Bool) (w : Word Bool) : Word Bool :=
  .mul (.mul (lit s) w) (.inv (lit s))
def fork (s : List Bool) (a b : Word Bool) := bracket a (conjugate s b)

theorem lit_deep (s : List Bool) : Deep 1 (lit s) := by
  intro K _ c z hc hz
  induction s with
  | nil => exact Subgroup.one_mem _
  | cons i s ih => exact Subgroup.mul_mem _ (hc i) ih

theorem lit_eval {K : Type} [Group K] (s : List Bool) (c : Bool → K) (z y : ℕ → K) :
    (lit s).eval c z = (lit s).eval c y := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [lit,Word.eval,ih]

def val (s : List Bool) := (lit s).eval C (fun _ => 1)

structure Cert (w : Word Bool) (d : ℕ) (a : S) (L : List S) : Prop where
  deep : Deep d w
  at_one : ∀ z, z 0 = 1 → w.eval C z = a
  kills : ∀ z, z 0 ∈ L → w.eval C z = 1

theorem single (s : List Bool) (b a : S) (e : val s = b) (h : b⁻¹ = a) :
    Cert (leaf s) 1 a [b] := by
  constructor
  · intro K _ c z hc hz
    exact Subgroup.mul_mem _ (hz 0) (Subgroup.inv_mem _ (lit_deep s K c z hc hz))
  · intro z hz
    rw [leaf,Word.eval,Word.eval,Word.eval,hz,lit_eval s C z (fun _ => 1),one_mul]
    exact (congrArg Inv.inv e).trans h
  · intro z hz
    rw [List.mem_singleton] at hz
    rw [leaf,Word.eval,Word.eval,Word.eval,hz,lit_eval s C z (fun _ => 1),←e]
    exact mul_inv_cancel _

theorem extra (s : List Bool) (a : S) (e : val s = a) : Cert (lit s) 1 a [] :=
  ⟨lit_deep s,fun z _ => (lit_eval s C z _).trans e, fun _ h => (List.not_mem_nil h).elim⟩

theorem move {w : Word Bool} {d : ℕ} {a : S} {L : List S}
    (s : List Bool) (h : Cert w d a L) (b : S) (e : val s * a * (val s)⁻¹ = b) :
    Cert (conjugate s w) d b L := by
  constructor
  · intro K _ c z hc hz
    exact (derivedSeries_normal K d).conj_mem _ (h.deep K c z hc hz) _
  · intro z hz
    rw [conjugate,Word.eval,Word.eval,Word.eval,h.at_one z hz,lit_eval s C z (fun _ => 1)]
    exact e
  · intro z hz
    rw [conjugate,Word.eval,Word.eval,Word.eval,h.kills z hz,mul_one,mul_inv_cancel]

theorem pair_cert {w v : Word Bool} {d : ℕ} {a b : S} {L R : List S}
    (s : List Bool) (l : Cert w d a L) (r : Cert v d b R)
    (u x : S) (hu : val s * b * (val s)⁻¹ = u) (hx : a*u*a⁻¹*u⁻¹ = x) :
    Cert (fork s w v) (d+1) x (L++R) := by
  have t := move s r u hu
  constructor
  · intro K _ c z hc hz
    exact Subgroup.commutator_mem_commutator (l.deep K c z hc hz) (t.deep K c z hc hz)
  · intro z hz
    simp only [fork,bracket,Word.eval,l.at_one z hz,t.at_one z hz]
    exact hx
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · simp only [fork,bracket,Word.eval,l.kills z h,inv_one,one_mul,mul_one,mul_inv_cancel]
    · simp only [fork,bracket,Word.eval,t.kills z h,inv_one,mul_one,mul_inv_cancel]

theorem check {w : Word Bool} {x : S} {L : List S}
    (h : Cert w 7 x L) (order : g00::L = allElements) (bad : x*M ≠ M*x) :
    Blocked (boundary w) S ∧ Function.Bijective (Derived.induce 7 (inc w)) := by
  refine ⟨certificate w M N (by decide +kernel) ?_,
    Derived.band_bijective _ _ _ _ h.deep in_derived⟩
  intro X he
  change rel w C M X = 1 at he
  rw [rel_iff,band] at he
  by_cases hx : X = M
  · rw [h.at_one _ ((Prescribe.shift_one _ _).mpr hx),hx] at he
    exact bad (mul_inv_eq_iff_eq_mul.mp he.symm)
  · have ht : tr M X 0 ∈ tab := by rw [exhaustive];exact Finset.mem_univ _
    change tr M X 0 ∈ allElements at ht
    rw [←order,List.mem_cons] at ht
    have hz : tr M X 0 ≠ g00 := fun eq => hx ((Prescribe.shift_one M X).mp
      (eq.trans (by decide +kernel)))
    rw [h.kills _ (ht.resolve_left hz),one_mul,inv_one,mul_one] at he
    exact hx he
end BK.Square.Tree
