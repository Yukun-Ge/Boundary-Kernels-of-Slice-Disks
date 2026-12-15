import BoundaryKernels.Leaves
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

theorem r00 : line g00 := by decide +kernel
theorem r01 : line g01 := by decide +kernel
theorem r02 : line g02 := by decide +kernel
theorem r03 : line g03 := by decide +kernel
theorem r04 : line g04 := by decide +kernel
theorem r05 : line g05 := by decide +kernel
theorem r06 : line g06 := by decide +kernel
theorem r07 : line g07 := by decide +kernel
theorem r08 : line g08 := by decide +kernel
theorem r09 : line g09 := by decide +kernel
theorem r10 : line g10 := by decide +kernel
theorem r11 : line g11 := by decide +kernel
theorem r12 : line g12 := by decide +kernel
theorem r13 : line g13 := by decide +kernel
theorem r14 : line g14 := by decide +kernel
theorem r15 : line g15 := by decide +kernel
theorem r16 : line g16 := by decide +kernel
theorem r17 : line g17 := by decide +kernel
theorem r18 : line g18 := by decide +kernel
theorem r19 : line g19 := by decide +kernel
theorem r20 : line g20 := by decide +kernel
theorem r21 : line g21 := by decide +kernel
theorem r22 : line g22 := by decide +kernel
theorem r23 : line g23 := by decide +kernel
theorem r24 : line g24 := by decide +kernel
theorem r25 : line g25 := by decide +kernel
theorem r26 : line g26 := by decide +kernel
theorem r27 : line g27 := by decide +kernel
theorem r28 : line g28 := by decide +kernel
theorem r29 : line g29 := by decide +kernel
theorem r30 : line g30 := by decide +kernel
theorem r31 : line g31 := by decide +kernel
theorem r32 : line g32 := by decide +kernel
theorem r33 : line g33 := by decide +kernel
theorem r34 : line g34 := by decide +kernel
theorem r35 : line g35 := by decide +kernel
theorem r36 : line g36 := by decide +kernel
theorem r37 : line g37 := by decide +kernel
theorem r38 : line g38 := by decide +kernel
theorem r39 : line g39 := by decide +kernel
theorem r40 : line g40 := by decide +kernel
theorem r41 : line g41 := by decide +kernel
theorem r42 : line g42 := by decide +kernel
theorem r43 : line g43 := by decide +kernel
theorem r44 : line g44 := by decide +kernel
theorem r45 : line g45 := by decide +kernel
theorem r46 : line g46 := by decide +kernel
theorem r47 : line g47 := by decide +kernel
theorem r48 : line g48 := by decide +kernel
theorem r49 : line g49 := by decide +kernel
theorem r50 : line g50 := by decide +kernel
theorem r51 : line g51 := by decide +kernel
theorem r52 : line g52 := by decide +kernel
theorem r53 : line g53 := by decide +kernel
theorem r54 : line g54 := by decide +kernel
theorem r55 : line g55 := by decide +kernel
theorem r56 : line g56 := by decide +kernel
theorem r57 : line g57 := by decide +kernel
theorem r58 : line g58 := by decide +kernel
theorem r59 : line g59 := by decide +kernel

theorem mem (m : S) : m ∈ allElements := by
  change m ∈ tab
  rw [exhaustive];exact Finset.mem_univ _
theorem tested (m n : S) : test m n := by
  have all : ∀ a ∈ allElements, line a := by
    simp only [allElements,List.forall_mem_cons]
    exact ⟨r00,r01,r02,r03,r04,r05,r06,r07,r08,r09,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,by simp⟩
  exact of_decide_eq_true (List.all_eq_true.mp (all m (mem m)) n (mem n))
end BK.Square.Tree
