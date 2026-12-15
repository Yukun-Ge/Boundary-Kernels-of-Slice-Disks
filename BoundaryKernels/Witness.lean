import BoundaryKernels.Square
import Mathlib.GroupTheory.Perm.Fin

/-!
Two explicit witnesses. All finite reductions use the Lean kernel.
We multiply permutations rightmost first, with labels 0,...,n-1.
-/
namespace BK.Square
open Equiv

abbrev S3 := Perm (Fin 3)
abbrev S4 := Perm (Fin 4)
def M3 : S3 := swap 0 1
def N3 : S3 := swap 1 2
/-- (a b c d) in cycle notation when the four letters are distinct. -/
def cycle4 (a b c d : Fin 4) : S4 := swap a d * swap a c * swap a b
def M4 : S4 := cycle4 0 1 2 3
def N4 : S4 := cycle4 0 1 3 2

theorem braid3 : M3 * N3 * M3 = N3 * M3 * N3 := by decide +kernel
theorem braid4 : M4 * N4 * M4 = N4 * M4 * N4 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem no3 : ∀ X : S3, rel linear (letters M3 N3) M3 X ≠ 1 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem no4 : ∀ X : S4, rel comm (letters M4 N4) M4 X ≠ 1 := by decide +kernel


theorem blocked3 : Blocked (boundary linear) S3 := certificate linear M3 N3 braid3 no3
theorem blocked4 : Blocked (boundary comm) S4 := certificate comm M4 N4 braid4 no4

lemma old_kernel_nontrivial : ∃ b : Boundary, old b = 1 ∧ b ≠ 1 :=
  nontrivial_old_kernel M3 N3 braid3 (by decide +kernel)

/-- A control for the direction of the band. Inverting only the word
restores an extension of this specific representation. -/
theorem inverse_control : Extends (boundary linear.inv) ((rep M3 N3 braid3).comp old) := by
  have ok : ∃ X : S3, rel linear.inv (letters M3 N3) M3 X = 1 := by decide +kernel
  obtain ⟨p,hp⟩ := (Attach.extends_iff linear.inv c μ (rep M3 N3 braid3)).mpr (by
    simpa only [c, map_letters, rep_mu, rep_nu] using ok)
  exact ⟨p, congrArg (fun f : T →* S3 => f.comp old) hp⟩

/-- The two arrows have the same nontrivial kernel. No choice of
meridians or of the two local summands allows an isomorphism of arrows,
even up to arbitrary automorphisms of the boundary group. -/
theorem square3 :
    (boundary linear).ker = old.ker ∧
    (∃ b : Boundary, old b = 1 ∧ b ≠ 1) ∧
    ∀ (m : Disk linear) (n : T), ¬ StableIso (boundary linear) old m n :=
  ⟨same_kernel linear, old_kernel_nontrivial, excludes_onto blocked3 old old_onto⟩

theorem square4 :
    (boundary comm).ker = old.ker ∧
    (∃ b : Boundary, old b = 1 ∧ b ≠ 1) ∧
    ∀ (m : Disk comm) (n : T), ¬ StableIso (boundary comm) old m n :=
  ⟨same_kernel comm, old_kernel_nontrivial, excludes_onto blocked4 old old_onto⟩

/-- Neither new arrow can be stably isomorphic to *any* surjective arrow,
including arrows with possibly different domains and target groups. -/
theorem no_onto_representative {B G : Type} [Group B] [Group G] (i : B →* G)
    (hi : Function.Surjective i) :
    (∀ m n, ¬ StableIso (boundary linear) i m n) ∧
    (∀ m n, ¬ StableIso (boundary comm) i m n) :=
  ⟨excludes_onto blocked3 i hi, excludes_onto blocked4 i hi⟩

end BK.Square
