"""Generate universal finite tests. The 60 individual proofs all use kernel reduction."""
print("""import BoundaryKernels.Leaves
namespace BK.Square.Tree
open Triangle
set_option maxHeartbeats 12000000
set_option maxRecDepth 11000

def test (m n : S) : Prop :=
  m*n*m = n*m*n → (letters m n false * letters m n true =
    letters m n true * letters m n false ∨ triangle (m*n*m) (m*n))
instance (m n : S) : Decidable (test m n) := by unfold test; infer_instance

def line (m : S) := allElements.all (fun n => decide (test m n)) = true
instance (m : S) : Decidable (line m) := by unfold line;infer_instance
""")
for i in range(60):
 print(f'theorem r{i:02} : line g{i:02} := by decide +kernel')
print('''
theorem mem (m : S) : m ∈ allElements := by
  change m ∈ tab
  rw [exhaustive];exact Finset.mem_univ _
theorem tested (m n : S) : test m n := by
  have all : ∀ a ∈ allElements, line a := by
    simp only [allElements,List.forall_mem_cons]
    exact ⟨'''+','.join(f'r{i:02}' for i in range(60))+''',by simp⟩
  exact of_decide_eq_true (List.all_eq_true.mp (all m (mem m)) n (mem n))
end BK.Square.Tree''')
