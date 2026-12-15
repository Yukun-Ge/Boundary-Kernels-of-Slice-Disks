import BoundaryKernels.Triangle
import BoundaryKernels.Counting
open Equiv
namespace BK.Square.Table4
abbrev S := Equiv.Perm (Fin 4)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

def x0 : S :=
  ⟨![0,1,2,3], ![0,1,2,3], by decide +kernel, by decide +kernel⟩
def x1 : S :=
  ⟨![0,1,3,2], ![0,1,3,2], by decide +kernel, by decide +kernel⟩
def x2 : S :=
  ⟨![0,2,1,3], ![0,2,1,3], by decide +kernel, by decide +kernel⟩
def x3 : S :=
  ⟨![0,2,3,1], ![0,3,1,2], by decide +kernel, by decide +kernel⟩
def x4 : S :=
  ⟨![0,3,1,2], ![0,2,3,1], by decide +kernel, by decide +kernel⟩
def x5 : S :=
  ⟨![0,3,2,1], ![0,3,2,1], by decide +kernel, by decide +kernel⟩
def x6 : S :=
  ⟨![1,0,2,3], ![1,0,2,3], by decide +kernel, by decide +kernel⟩
def x7 : S :=
  ⟨![1,0,3,2], ![1,0,3,2], by decide +kernel, by decide +kernel⟩
def x8 : S :=
  ⟨![1,2,0,3], ![2,0,1,3], by decide +kernel, by decide +kernel⟩
def x9 : S :=
  ⟨![1,2,3,0], ![3,0,1,2], by decide +kernel, by decide +kernel⟩
def x10 : S :=
  ⟨![1,3,0,2], ![2,0,3,1], by decide +kernel, by decide +kernel⟩
def x11 : S :=
  ⟨![1,3,2,0], ![3,0,2,1], by decide +kernel, by decide +kernel⟩
def x12 : S :=
  ⟨![2,0,1,3], ![1,2,0,3], by decide +kernel, by decide +kernel⟩
def x13 : S :=
  ⟨![2,0,3,1], ![1,3,0,2], by decide +kernel, by decide +kernel⟩
def x14 : S :=
  ⟨![2,1,0,3], ![2,1,0,3], by decide +kernel, by decide +kernel⟩
def x15 : S :=
  ⟨![2,1,3,0], ![3,1,0,2], by decide +kernel, by decide +kernel⟩
def x16 : S :=
  ⟨![2,3,0,1], ![2,3,0,1], by decide +kernel, by decide +kernel⟩
def x17 : S :=
  ⟨![2,3,1,0], ![3,2,0,1], by decide +kernel, by decide +kernel⟩
def x18 : S :=
  ⟨![3,0,1,2], ![1,2,3,0], by decide +kernel, by decide +kernel⟩
def x19 : S :=
  ⟨![3,0,2,1], ![1,3,2,0], by decide +kernel, by decide +kernel⟩
def x20 : S :=
  ⟨![3,1,0,2], ![2,1,3,0], by decide +kernel, by decide +kernel⟩
def x21 : S :=
  ⟨![3,1,2,0], ![3,1,2,0], by decide +kernel, by decide +kernel⟩
def x22 : S :=
  ⟨![3,2,0,1], ![2,3,1,0], by decide +kernel, by decide +kernel⟩
def x23 : S :=
  ⟨![3,2,1,0], ![3,2,1,0], by decide +kernel, by decide +kernel⟩
def xs : List S := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23]
theorem nodup : xs.Nodup := by decide +kernel
def allS : Finset S := ⟨xs, nodup⟩
theorem complete : allS = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl
def good (m n : S) : Bool :=
  decide (m*n*m = n*m*n) &&
    xs.all (fun x => decide (rel comm (letters m n) m x ≠ 1))

/- The order is immaterial. Lean checks that the list is exhaustive and
has no duplicates. The faster table is used only to evaluate the finite sum. -/
theorem mem_all (x : S) : x ∈ xs := by
  change x ∈ allS
  rw [complete]
  exact Finset.mem_univ _

theorem correct (m n : S) : good m n = true ↔ sat comm (m,n) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_all,
    forall_const, sat]

theorem sum_all (f : S → ℕ) : (∑ m : S, f m) = (xs.map f).sum := by
  rw [← complete, allS, Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe]

def row (m : S) : ℕ := (xs.map (fun n => if good m n then (1:ℕ) else 0)).sum

theorem row_eq (m : S) :
    (∑ n : S, if sat comm (m,n) then (1:ℕ) else 0) = row m := by
  rw [sum_all]
  simp only [row, correct]

theorem count00 : row x0 = 0 := by decide +kernel
theorem count01 : row x1 = 0 := by decide +kernel
theorem count02 : row x2 = 0 := by decide +kernel
theorem count03 : row x3 = 0 := by decide +kernel
theorem count04 : row x4 = 0 := by decide +kernel
theorem count05 : row x5 = 0 := by decide +kernel
theorem count06 : row x6 = 0 := by decide +kernel
theorem count07 : row x7 = 0 := by decide +kernel
theorem count08 : row x8 = 0 := by decide +kernel
theorem count09 : row x9 = 4 := by decide +kernel
theorem count10 : row x10 = 4 := by decide +kernel
theorem count11 : row x11 = 0 := by decide +kernel
theorem count12 : row x12 = 0 := by decide +kernel
theorem count13 : row x13 = 4 := by decide +kernel
theorem count14 : row x14 = 0 := by decide +kernel
theorem count15 : row x15 = 0 := by decide +kernel
theorem count16 : row x16 = 0 := by decide +kernel
theorem count17 : row x17 = 4 := by decide +kernel
theorem count18 : row x18 = 4 := by decide +kernel
theorem count19 : row x19 = 0 := by decide +kernel
theorem count20 : row x20 = 0 := by decide +kernel
theorem count21 : row x21 = 0 := by decide +kernel
theorem count22 : row x22 = 4 := by decide +kernel
theorem count23 : row x23 = 0 := by decide +kernel


theorem total : (xs.map row).sum = 24 := by
  simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    count00, count01, count02, count03, count04, count05,
    count06, count07, count08, count09, count10, count11,
    count12, count13, count14, count15, count16, count17,
    count18, count19, count20, count21, count22, count23]
  rfl

end BK.Square.Table4

namespace BK.Square

theorem defect4 : defect (boundary comm) S4 = 24 := by
  rw [defect_eq, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Table4.row_eq]
  rw [Table4.sum_all, Table4.total]

set_option maxHeartbeats 3000000 in
theorem defect3 : defect (boundary linear) S3 = 6 := by
  rw [defect_eq]
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem defect3_reversed : defect (boundary linear.inv) S3 = 0 := by
  rw [defect_eq]
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem defect_comm3 : defect (boundary comm) S3 = 0 := by
  rw [defect_eq]
  decide +kernel

end BK.Square

/-! All sixty even permutations, with inverses, parity, distinctness and
exhaustion checked inside Lean. Each row is reduced by the kernel. -/
namespace BK.Square.Triangle
open Equiv Equiv.Perm
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def g00 : S := ⟨⟨![0,1,2,3,4],![0,1,2,3,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g01 : S := ⟨⟨![0,1,3,4,2],![0,1,4,2,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g02 : S := ⟨⟨![0,1,4,2,3],![0,1,3,4,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g03 : S := ⟨⟨![0,2,1,4,3],![0,2,1,4,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g04 : S := ⟨⟨![0,2,3,1,4],![0,3,1,2,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g05 : S := ⟨⟨![0,2,4,3,1],![0,4,1,3,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g06 : S := ⟨⟨![0,3,1,2,4],![0,2,3,1,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g07 : S := ⟨⟨![0,3,2,4,1],![0,4,2,1,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g08 : S := ⟨⟨![0,3,4,1,2],![0,3,4,1,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g09 : S := ⟨⟨![0,4,1,3,2],![0,2,4,3,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g10 : S := ⟨⟨![0,4,2,1,3],![0,3,2,4,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g11 : S := ⟨⟨![0,4,3,2,1],![0,4,3,2,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g12 : S := ⟨⟨![1,0,2,4,3],![1,0,2,4,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g13 : S := ⟨⟨![1,0,3,2,4],![1,0,3,2,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g14 : S := ⟨⟨![1,0,4,3,2],![1,0,4,3,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g15 : S := ⟨⟨![1,2,0,3,4],![2,0,1,3,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g16 : S := ⟨⟨![1,2,3,4,0],![4,0,1,2,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g17 : S := ⟨⟨![1,2,4,0,3],![3,0,1,4,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g18 : S := ⟨⟨![1,3,0,4,2],![2,0,4,1,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g19 : S := ⟨⟨![1,3,2,0,4],![3,0,2,1,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g20 : S := ⟨⟨![1,3,4,2,0],![4,0,3,1,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g21 : S := ⟨⟨![1,4,0,2,3],![2,0,3,4,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g22 : S := ⟨⟨![1,4,2,3,0],![4,0,2,3,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g23 : S := ⟨⟨![1,4,3,0,2],![3,0,4,2,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g24 : S := ⟨⟨![2,0,1,3,4],![1,2,0,3,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g25 : S := ⟨⟨![2,0,3,4,1],![1,4,0,2,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g26 : S := ⟨⟨![2,0,4,1,3],![1,3,0,4,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g27 : S := ⟨⟨![2,1,0,4,3],![2,1,0,4,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g28 : S := ⟨⟨![2,1,3,0,4],![3,1,0,2,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g29 : S := ⟨⟨![2,1,4,3,0],![4,1,0,3,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g30 : S := ⟨⟨![2,3,0,1,4],![2,3,0,1,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g31 : S := ⟨⟨![2,3,1,4,0],![4,2,0,1,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g32 : S := ⟨⟨![2,3,4,0,1],![3,4,0,1,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g33 : S := ⟨⟨![2,4,0,3,1],![2,4,0,3,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g34 : S := ⟨⟨![2,4,1,0,3],![3,2,0,4,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g35 : S := ⟨⟨![2,4,3,1,0],![4,3,0,2,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g36 : S := ⟨⟨![3,0,1,4,2],![1,2,4,0,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g37 : S := ⟨⟨![3,0,2,1,4],![1,3,2,0,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g38 : S := ⟨⟨![3,0,4,2,1],![1,4,3,0,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g39 : S := ⟨⟨![3,1,0,2,4],![2,1,3,0,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g40 : S := ⟨⟨![3,1,2,4,0],![4,1,2,0,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g41 : S := ⟨⟨![3,1,4,0,2],![3,1,4,0,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g42 : S := ⟨⟨![3,2,0,4,1],![2,4,1,0,3],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g43 : S := ⟨⟨![3,2,1,0,4],![3,2,1,0,4],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g44 : S := ⟨⟨![3,2,4,1,0],![4,3,1,0,2],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g45 : S := ⟨⟨![3,4,0,1,2],![2,3,4,0,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g46 : S := ⟨⟨![3,4,1,2,0],![4,2,3,0,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g47 : S := ⟨⟨![3,4,2,0,1],![3,4,2,0,1],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g48 : S := ⟨⟨![4,0,1,2,3],![1,2,3,4,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g49 : S := ⟨⟨![4,0,2,3,1],![1,4,2,3,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g50 : S := ⟨⟨![4,0,3,1,2],![1,3,4,2,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g51 : S := ⟨⟨![4,1,0,3,2],![2,1,4,3,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g52 : S := ⟨⟨![4,1,2,0,3],![3,1,2,4,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g53 : S := ⟨⟨![4,1,3,2,0],![4,1,3,2,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g54 : S := ⟨⟨![4,2,0,1,3],![2,3,1,4,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g55 : S := ⟨⟨![4,2,1,3,0],![4,2,1,3,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g56 : S := ⟨⟨![4,2,3,0,1],![3,4,1,2,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g57 : S := ⟨⟨![4,3,0,2,1],![2,4,3,1,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g58 : S := ⟨⟨![4,3,1,0,2],![3,2,4,1,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def g59 : S := ⟨⟨![4,3,2,1,0],![4,3,2,1,0],by decide +kernel,by decide +kernel⟩,
  mem_alternatingGroup.mpr (by decide +kernel)⟩
def allElements : List S := [
  g00,g01,g02,g03,g04,g05,g06,g07,g08,g09,
  g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,
  g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,
  g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,
  g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,
  g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
theorem noncommuting : BK.Interp.Nonabelian S := by
  intro h
  exact (show g01*g03 ≠ g03*g01 by decide +kernel) (h _ _)

theorem nodup : allElements.Nodup := by decide +kernel
def tab : Finset S := ⟨allElements,nodup⟩
theorem exhaustive : tab = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [← Nat.card_eq_fintype_card,order]
  rfl
theorem sum_table (f : S → ℕ) : (∑ a : S, f a) = (allElements.map f).sum := by
  rw [← exhaustive,tab,Finset.sum_mk,Multiset.map_coe,Multiset.sum_coe]
def row (u : S) : ℕ := (allElements.map (fun v => if triangle u v then 1 else 0)).sum

theorem c00 : row g00 = 0 := by decide +kernel
theorem c01 : row g01 = 0 := by decide +kernel
theorem c02 : row g02 = 0 := by decide +kernel
theorem c03 : row g03 = 8 := by decide +kernel
theorem c04 : row g04 = 0 := by decide +kernel
theorem c05 : row g05 = 0 := by decide +kernel
theorem c06 : row g06 = 0 := by decide +kernel
theorem c07 : row g07 = 0 := by decide +kernel
theorem c08 : row g08 = 8 := by decide +kernel
theorem c09 : row g09 = 0 := by decide +kernel
theorem c10 : row g10 = 0 := by decide +kernel
theorem c11 : row g11 = 8 := by decide +kernel
theorem c12 : row g12 = 8 := by decide +kernel
theorem c13 : row g13 = 8 := by decide +kernel
theorem c14 : row g14 = 8 := by decide +kernel
theorem c15 : row g15 = 0 := by decide +kernel
theorem c16 : row g16 = 0 := by decide +kernel
theorem c17 : row g17 = 0 := by decide +kernel
theorem c18 : row g18 = 0 := by decide +kernel
theorem c19 : row g19 = 0 := by decide +kernel
theorem c20 : row g20 = 0 := by decide +kernel
theorem c21 : row g21 = 0 := by decide +kernel
theorem c22 : row g22 = 0 := by decide +kernel
theorem c23 : row g23 = 0 := by decide +kernel
theorem c24 : row g24 = 0 := by decide +kernel
theorem c25 : row g25 = 0 := by decide +kernel
theorem c26 : row g26 = 0 := by decide +kernel
theorem c27 : row g27 = 8 := by decide +kernel
theorem c28 : row g28 = 0 := by decide +kernel
theorem c29 : row g29 = 0 := by decide +kernel
theorem c30 : row g30 = 8 := by decide +kernel
theorem c31 : row g31 = 0 := by decide +kernel
theorem c32 : row g32 = 0 := by decide +kernel
theorem c33 : row g33 = 8 := by decide +kernel
theorem c34 : row g34 = 0 := by decide +kernel
theorem c35 : row g35 = 0 := by decide +kernel
theorem c36 : row g36 = 0 := by decide +kernel
theorem c37 : row g37 = 0 := by decide +kernel
theorem c38 : row g38 = 0 := by decide +kernel
theorem c39 : row g39 = 0 := by decide +kernel
theorem c40 : row g40 = 0 := by decide +kernel
theorem c41 : row g41 = 8 := by decide +kernel
theorem c42 : row g42 = 0 := by decide +kernel
theorem c43 : row g43 = 8 := by decide +kernel
theorem c44 : row g44 = 0 := by decide +kernel
theorem c45 : row g45 = 0 := by decide +kernel
theorem c46 : row g46 = 0 := by decide +kernel
theorem c47 : row g47 = 8 := by decide +kernel
theorem c48 : row g48 = 0 := by decide +kernel
theorem c49 : row g49 = 0 := by decide +kernel
theorem c50 : row g50 = 0 := by decide +kernel
theorem c51 : row g51 = 0 := by decide +kernel
theorem c52 : row g52 = 0 := by decide +kernel
theorem c53 : row g53 = 8 := by decide +kernel
theorem c54 : row g54 = 0 := by decide +kernel
theorem c55 : row g55 = 8 := by decide +kernel
theorem c56 : row g56 = 0 := by decide +kernel
theorem c57 : row g57 = 0 := by decide +kernel
theorem c58 : row g58 = 0 := by decide +kernel
theorem c59 : row g59 = 8 := by decide +kernel

theorem count : Nat.card ↥chosen = 120 := by
  rw [Nat.card_congr param,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_prod_type]
  have e (m : S) : (∑ n : S, if triangle m n then 1 else 0 : ℕ) = row m :=
    sum_table _
  simp only [e]
  rw [sum_table]
  simp only [allElements,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    c00,c01,c02,c03,c04,c05,c06,c07,c08,c09,
    c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,
    c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,
    c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,
    c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,
    c50,c51,c52,c53,c54,c55,c56,c57,c58,c59]
  rfl

theorem nonempty : chosen.Nonempty := by
  have h := Nat.card_pos_iff.mp (show 0 < Nat.card ↥chosen by rw [count]; decide)
  exact Set.nonempty_coe_sort.mp h.1

/-- Proposition 6.1 at the level of the actual one-relator quotient.
The word is obtained by simultaneous interpolation, so this proof does
not depend on a precomputed word or a classification of small groups. -/
theorem sixty :
    ∃ w, Prescribe.Outcome old μ chosen 7 w ∧
      defect ((Prescribe.attach w μ).comp old) S = 120 ∧
      LeastOrder ((Prescribe.attach w μ).comp old) 60 := by
  letI := trefoil_fg
  obtain ⟨w,h⟩ := Prescribe.theorem_5_2 noncommuting old old_onto meridian selection 7 (by decide)
  exact ⟨w,h,h.count.trans count,order ▸ h.least nonempty⟩

end BK.Square.Triangle
