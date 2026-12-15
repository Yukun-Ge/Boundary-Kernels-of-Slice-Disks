import BoundaryKernels.Derived
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! Simultaneous evaluation with constraints. The finite list of forbidden
maps is represented by its set of kernels, so their targets may differ. -/
noncomputable section
namespace BK.Interp
open Subgroup Function
variable {P S F G : Type} [Group P] [Group S] [Group F] [Group G]

def Nonabelian (S : Type) [Group S] : Prop := ¬ ∀ a b : S, a * b = b * a

theorem finite_hom [Group.FG G] [Finite F] : Finite (G →* F) := by
  obtain ⟨u,hu⟩ := (Group.fg_def.mp (inferInstance : Group.FG G))
  refine Finite.of_injective (fun f : G →* F => fun a : ↥u => f a.val) ?_
  exact fun _ _ e => MonoidHom.eq_of_eqOn_dense hu fun a ha => congrFun e ⟨a,ha⟩

theorem compare (p : P →* F) (q : P →* S) (h : p.ker ≤ q.ker)
    (hq : Surjective q) :
    ∃ r : p.range →* S, Surjective r ∧ ∀ x, r (p.rangeRestrict x) = q x := by
  let f := p.rangeRestrict
  have hf : Surjective f := p.rangeRestrict_surjective
  have hk : f.ker ≤ q.ker := by
    intro x hx
    exact h (show p x = 1 from congrArg Subtype.val (show f x = 1 from hx))
  let t : {a : P →* S // f.ker ≤ a.ker} := ⟨q,hk⟩
  let r := f.liftOfSurjective hf t
  have hr : r.comp f = q := f.liftOfRightInverse_comp _ (rightInverse_surjInv hf) t
  refine ⟨r,?_,fun x => DFunLike.congr_fun hr x⟩
  intro s
  obtain ⟨x,rfl⟩ := hq s
  exact ⟨f x, DFunLike.congr_fun hr x⟩

theorem size [Finite F] (p : P →* F) (q : P →* S) (h : p.ker ≤ q.ker)
    (hq : Surjective q) : Nat.card S ≤ Nat.card F := by
  obtain ⟨r,hr,_⟩ := compare p q h hq
  exact (Nat.card_le_card_of_surjective r hr).trans
    (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ p.range))))

theorem automorphism [Finite S] (p q : P →* S) (h : p.ker ≤ q.ker) (hq : Surjective q) :
    ∃ e : S ≃* S, ∀ x, p x = e (q x) := by
  obtain ⟨r,hr,t⟩ := compare p q h hq
  have hs := Nat.card_le_card_of_surjective r hr
  have hv : Injective (fun x : p.range => x.val) := Subtype.val_injective
  have hb : Bijective r := (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hr,le_antisymm (Nat.card_le_card_of_injective _ hv) hs⟩
  have hp : Surjective p.range.subtype :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hv,le_antisymm
      (Nat.card_le_card_of_injective _ hv) hs⟩).2
  let a := MulEquiv.ofBijective r hb
  let b := MulEquiv.ofBijective p.range.subtype ⟨hv,hp⟩
  refine ⟨a.symm.trans b,fun x => ?_⟩
  change b (p.rangeRestrict x) = b (a.symm (q x))
  rw [← t x]
  exact congrArg b (a.symm_apply_apply _).symm

variable [IsSimpleGroup S]
theorem perfect (ha : Nonabelian S) : ⁅(⊤ : Subgroup S),(⊤ : Subgroup S)⁆ = ⊤ := by
  rcases (commutator_normal (⊤ : Subgroup S) ⊤).eq_bot_or_eq_top with h|h
  · exact False.elim (ha (IsSimpleGroup.comm_iff_isSolvable.mpr ⟨⟨1,h⟩⟩))
  · exact h

theorem centerless (ha : Nonabelian S) : center S = ⊥ := by
  rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h|h
  · exact h
  · exact False.elim (ha (fun a b => mem_center_iff.mp (h.symm ▸ mem_top b : b ∈ center S) a))

theorem one_slot (ha : Nonabelian S) (q : P →* S) (hq : Surjective q)
    (a : ℕ) (K : Set (Subgroup P)) (hK : K.Finite)
    (ok : ∀ N ∈ K, N.Normal ∧ ¬ N ≤ q.ker) :
    ∀ s : S, ∃ x ∈ derivedSeries P a, (∀ N ∈ K, x ∈ N) ∧ q x = s := by
  have hd : (derivedSeries P a).map q = ⊤ := by
    rw [map_derivedSeries_eq hq]
    induction a with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ,ih,perfect ha]
  suffices ∃ D : Subgroup P, D.Normal ∧ D ≤ derivedSeries P a ∧
      (∀ N ∈ K, D ≤ N) ∧ D.map q = ⊤ by
    obtain ⟨D,_,hD,hle,e⟩ := this
    intro s
    obtain ⟨x,hx,h⟩ := (show s ∈ D.map q from e.symm ▸ mem_top s)
    exact ⟨x,hD hx,fun N hn => hle N hn hx,h⟩
  induction K, hK using Set.Finite.induction_on with
  | empty => exact ⟨_,derivedSeries_normal P a,le_rfl,by simp,hd⟩
  | @insert N K _ _ ih =>
    haveI : N.Normal := (ok N (Set.mem_insert _ _)).1
    obtain ⟨D,hD,d,u,e⟩ := ih (fun M hm => ok M (Set.mem_insert_of_mem _ hm))
    haveI : D.Normal := hD
    have t := (Subgroup.Normal.map (inferInstance : N.Normal) q hq).eq_bot_or_eq_top.resolve_left
      (fun b => (ok N (Set.mem_insert _ _)).2 ((N.map_eq_bot_iff).mp b))
    refine ⟨D ⊓ N,inferInstance,inf_le_left.trans d,?_,?_⟩
    · intro M hm
      rcases Set.mem_insert_iff.mp hm with rfl|r
      · exact inf_le_right
      · exact inf_le_left.trans (u M r)
    · have l : (⁅D,N⁆).map q ≤ (D ⊓ N).map q := map_mono (commutator_le_inf _ _)
      rw [map_commutator,e,t,perfect ha] at l
      exact top_unique l


/-- Lemma 5.1, with a finite set of normal subgroups in place of the
kernels of a heterogeneous list of auxiliary maps. -/
theorem simultaneous [Finite S] {I : Type} [Finite I] (ha : Nonabelian S)
    (f : I → P →* S) (hf : ∀ i, Surjective (f i))
    (he : Injective (fun i => (f i).ker))
    (K : Set (Subgroup P)) (hK : K.Finite) (hn : ∀ N ∈ K, N.Normal)
    (avoid : ∀ i, ∀ N ∈ K, ¬ N ≤ (f i).ker)
    (a : ℕ) (c : I → S) :
    ∃ x ∈ derivedSeries P a, (∀ N ∈ K, x ∈ N) ∧ ∀ i, f i x = c i := by
  classical
  letI := Fintype.ofFinite I
  have unit (i : I) : ∃ x ∈ derivedSeries P a, (∀ N ∈ K, x ∈ N) ∧
      f i x = c i ∧ ∀ j, j ≠ i → f j x = 1 := by
    let A := (fun j => (f j).ker) '' {j | j ≠ i}
    have t : A.Finite := (Set.toFinite _).image _
    have h (N : Subgroup P) (hN : N ∈ K ∪ A) : N.Normal ∧ ¬ N ≤ (f i).ker := by
      rcases hN with h|⟨j,hj,rfl⟩
      · exact ⟨hn _ h,avoid i _ h⟩
      refine ⟨inferInstance,fun e => ?_⟩
      obtain ⟨u,hu⟩ := automorphism _ _ e (hf i)
      apply hj
      apply he
      ext x
      simp only [MonoidHom.mem_ker,hu,u.map_eq_one_iff]
    obtain ⟨x,hx,hK',eq⟩ := one_slot ha (f i) (hf i) a _ (hK.union t) h (c i)
    exact ⟨x,hx,fun N hN => hK' _ (Or.inl hN),eq,
      fun j hj => hK' _ (Or.inr ⟨j,hj,rfl⟩)⟩
  have aux (L : Finset I) : ∃ x ∈ derivedSeries P a, (∀ N ∈ K, x ∈ N) ∧
      ∀ i, f i x = if i ∈ L then c i else 1 := by
    induction L using Finset.induction_on with
    | empty => exact ⟨1,one_mem _,fun N _ => one_mem _,by simp⟩
    | @insert i L hi ih =>
      obtain ⟨x,hx,xK,eq,z⟩ := unit i
      obtain ⟨y,hy,yK,hy'⟩ := ih
      refine ⟨x*y,mul_mem hx hy,fun N hN => N.mul_mem (xK N hN) (yK N hN),fun j => ?_⟩
      rw [map_mul,hy']
      by_cases e : j = i
      · subst j; simp [eq,hi]
      · simp [z j e,e]
  simpa using aux Finset.univ
end BK.Interp
