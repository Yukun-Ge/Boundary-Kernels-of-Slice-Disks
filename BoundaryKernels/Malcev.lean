import BoundaryKernels.Residue

/-! Residual finiteness for finitely generated linear images, in the precise
form needed to pass from a surgery representation to a finite quotient. -/
noncomputable section
namespace BK.Filling
open Function Prescribe
variable {G K ι : Type} [Group G] [CommRing K] [Fintype ι] [DecidableEq ι]

theorem entries [Group.FG G] (q : G →* Matrix ι ι K) :
    ∃ A : Subalgebra ℤ K, Algebra.FiniteType ℤ A ∧ ∀ g i j, q g i j ∈ A := by
  obtain ⟨s,hs⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let S := Set.range fun u : ↥s × ι × ι => q u.1 u.2.1 u.2.2
  let A := Algebra.adjoin ℤ S
  have fin : A.FG := Subalgebra.fg_def.mpr ⟨S,Set.finite_range _,rfl⟩
  refine ⟨A,A.fg_iff_finiteType.mp fin,?_⟩
  intro g
  have hg : g ∈ Submonoid.closure (s : Set G) := by rw [hs];trivial
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    intro i j
    exact Algebra.subset_adjoin (show q x i j ∈ S from ⟨(⟨x,hx⟩,i,j),rfl⟩)
  | one =>
    intro i j
    rw [map_one,Matrix.one_apply]
    split
    · exact A.one_mem
    · exact A.zero_mem
  | mul x y _ _ hx hy =>
    intro i j
    rw [map_mul,Matrix.mul_apply]
    exact A.sum_mem fun a _ => A.mul_mem (hx i a) (hy a j)

theorem restrict (q : G →* Matrix ι ι K) (A : Subalgebra ℤ K)
    (he : ∀ g i j, q g i j ∈ A) :
    ∃ p : G →* Matrix ι ι A, ∀ g, A.val.toRingHom.mapMatrix (p g) = q g := by
  let f : Matrix ι ι A →+* Matrix ι ι K := A.val.toRingHom.mapMatrix
  have hf : Injective f := by
    intro a b h
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun m => m i j) h)
  let P : G → Matrix ι ι A := fun g i j => ⟨q g i j,he g i j⟩
  have h (g) : f (P g) = q g := rfl
  exact ⟨⟨⟨P,hf (by rw [h,map_one,map_one])⟩,fun x y =>
    hf (by rw [h,map_mul,map_mul,h,h])⟩,h⟩

theorem reduce [Algebra.FiniteType ℤ K] [IsDomain K] (p : G →* Matrix ι ι K)
    (x : G) (hx : p x ≠ 1) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (π : G →* F), π x ≠ 1 ∧ p.ker ≤ π.ker := by
  obtain ⟨i,j,h⟩ : ∃ i j, p x i j ≠ (1 : Matrix ι ι K) i j := by
    by_contra! h
    exact hx (Matrix.ext h)
  obtain ⟨k,g,hk,f,hf⟩ := residual _ (sub_ne_zero.mpr h)
  let r : Matrix ι ι K →+* Matrix ι ι k := f.mapMatrix
  let φ := r.toMonoidHom.comp p
  refine ⟨(Matrix ι ι k)ˣ,inferInstance,inferInstance,φ.toHomUnits,?_,?_⟩
  · intro he
    have hu : r (p x) = r 1 := (congrArg Units.val he).trans (map_one r).symm
    have eq : f (p x i j) = f ((1 : Matrix ι ι K) i j) :=
      congrArg (fun m => m i j) hu
    exact hf (by rw [map_sub,eq,sub_self])
  · intro a ha
    apply Units.ext
    change r (p a) = 1
    rw [show p a = 1 from ha,map_one]

theorem malcev [Group.FG G] [IsDomain K] (q : G →* Matrix ι ι K) (x : G) (hx : q x ≠ 1) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (π : G →* F), π x ≠ 1 ∧ q.ker ≤ π.ker := by
  obtain ⟨A,hA,he⟩ := entries q
  obtain ⟨p,hp⟩ := restrict q A he
  have hn : p x ≠ 1 := by
    intro e
    apply hx
    rw [←hp,e,map_one]
  obtain ⟨F,g,f,π,hπ,hker⟩ := reduce p x hn
  refine ⟨F,g,f,π,hπ,le_trans ?_ hker⟩
  intro a ha
  have hh : A.val.toRingHom.mapMatrix (p a) = A.val.toRingHom.mapMatrix (1 : Matrix ι ι A) :=
    (hp a).trans ((show q a = 1 from ha).trans (map_one _).symm)
  exact Matrix.ext fun i j => Subtype.ext (congrArg (fun m => m i j) hh)

/-- Nontrivial two-dimensional representations are sufficient. No residual
finiteness, group perfection, surgery group presentation or finite quotient
is assumed. q may be obtained by forgetting unitarity. -/
theorem linear_fillings [Group.FG G] [IsDomain K] {m l : G} (M : Meridian m)
    (hl : l ∈ derivedSeries G 1) (rep : ∀ b : ℕ, ∃ q : G →* Matrix (Fin 2) (Fin 2) K,
      q (m*l^b.factorial) = 1 ∧ ∃ x, q x ≠ 1) : Unbounded G := by
  apply unbounded M hl
  intro b
  obtain ⟨q,hq,x,hx⟩ := rep b
  obtain ⟨F,g,f,π,hπ,hker⟩ := malcev q x hx
  have hn : π.rangeRestrict x ≠ 1 := fun e => hπ (congrArg Subtype.val e)
  letI : Nontrivial π.range := ⟨π.rangeRestrict x,1,hn⟩
  exact ⟨_,π.range,inferInstance,inferInstance,inferInstance,π.rangeRestrict,
    π.rangeRestrict_surjective,Subtype.ext (hker hq),rfl⟩
end BK.Filling
