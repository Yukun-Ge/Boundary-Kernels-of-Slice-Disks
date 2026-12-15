import BoundaryKernels.Least

/-! Proposition A. A single boundary marking identifies both kernels.
The subsequent comparison of stabilized maps allows *any* boundary marking. -/
namespace BK.V9
open Square

variable {B G H : Type} [Group B] [Group G] [Group H]

/-- Input from the two exterior calculations, with the same boundary identification. -/
structure PairMarking (i : B →* G) (j : B →* H) where
  src : Boundary ≃* B
  left : T ≃* G
  right : Disk linear ≃* H
  fold_eq : ∀ x, left (old x) = i (src x)
  band_eq : ∀ x, right (boundary linear x) = j (src x)

/-- The algebraic part of Proposition A, transported to the supplied arrows. -/
theorem propositionA {i : B →* G} {j : B →* H} (p : PairMarking i j) :
    i.ker = j.ker ∧ (∃ b : B, i b = 1 ∧ b ≠ 1) ∧
    defect i S3 = 0 ∧ defect j S3 = 6 ∧ LeastOrder j 6 ∧
    ∀ (m : G) (n : H), ¬ StableIso i j m n := by
  have same : i.ker = j.ker := by
    ext x
    obtain ⟨y,rfl⟩ := p.src.surjective x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← p.fold_eq,← p.band_eq,
        map_eq_one_iff _ p.left.injective,map_eq_one_iff _ p.right.injective]
    exact Iff.of_eq (congrArg (fun k : Subgroup Boundary => y ∈ k) (same_kernel linear).symm)
  obtain ⟨y,hy,ny⟩ := old_kernel_nontrivial
  have left : defect i S3 = 0 :=
    (Nat.card_congr (failureEquiv (F := S3) p.src p.left p.fold_eq)).symm.trans
      (defect_onto old old_onto)
  have right : defect j S3 = 6 :=
    (Nat.card_congr (failureEquiv (F := S3) p.src p.right p.band_eq)).symm.trans defect3
  refine ⟨same,⟨p.src y,by rw [← p.fold_eq,hy,map_one],
    fun e => ny (p.src.injective (e.trans (map_one p.src).symm))⟩,left,right,?_,?_⟩
  · refine ⟨⟨S3,inferInstance,inferInstance,?_,transport p.src p.right p.band_eq blocked3⟩,?_⟩
    · rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; decide
    · intro F g h lt block
      apply Small.least6.2 F lt
      refine transport p.src.symm p.right.symm ?_ block
      intro x
      apply p.right.injective
      rw [p.right.apply_symm_apply,p.band_eq,p.src.apply_symm_apply]
  · intro m n iso
    have bad := iso.count S3
    rw [left,right] at bad
    contradiction

/-- The model arrows meet the hypotheses without any topological input. -/
theorem square_pair :
    old.ker = (boundary linear).ker ∧ (∃ b : Boundary, old b = 1 ∧ b ≠ 1) ∧
    defect old S3 = 0 ∧ defect (boundary linear) S3 = 6 ∧
    LeastOrder (boundary linear) 6 ∧
    ∀ (m : T) (n : Disk linear), ¬ StableIso old (boundary linear) m n :=
  propositionA ⟨MulEquiv.refl _,MulEquiv.refl _,MulEquiv.refl _,fun _ => rfl,fun _ => rfl⟩

end BK.V9
