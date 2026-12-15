import BoundaryKernels.Interpolate

/-!
Tests for the band equation. We work on a free group with one letter
for each element of G' and one extra generator. Passing to G' * Z need
not choose a normal form. Every evaluation factors through that quotient.
-/
noncomputable section
namespace BK.Prescribe
open Interp Function Subgroup
variable {G S F L : Type} [Group G] [Group S] [Group F] [Group L]

abbrev Co (G : Type) [Group G] := ↥(derivedSeries G 1)
abbrev P (G : Type) [Group G] := FreeGroup (Option (Co G))
def ev (q : G →* F) (y : F) : P G →* F :=
  FreeGroup.lift (fun t => match t with
    | none => y
    | some a => q a.val)

@[simp] theorem variable_ev (q : G →* F) (y : F) : ev q y (FreeGroup.of none) = y :=
  FreeGroup.lift.of
@[simp] theorem coeff_ev (q : G →* F) (y : F) (a : Co G) :
    ev q y (FreeGroup.of (some a)) = q a.val := FreeGroup.lift.of

theorem natural (e : F →* L) (q : G →* F) (y : F) :
    e.comp (ev q y) = ev (e.comp q) (e y) := by
  apply FreeGroup.ext_hom
  rintro (_|a) <;> simp

omit [Group S] in
theorem perm_model [Finite F] [Finite S] (h : Nat.card F ≤ Nat.card S) :
    ∃ e : F →* Equiv.Perm S, Injective e := by
  classical
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨(Equiv.Perm.viaEmbeddingHom j).comp (MulAction.toPermHom F F),
    (Equiv.Perm.viaEmbeddingHom_injective j).comp ?_⟩
  exact MulAction.toPerm_injective

/-- All kernels for smaller groups form a finite set, without a finite
generation assumption on the commutator subgroup. -/
def smaller (G S : Type) [Group G] : Set (Subgroup (P G)) :=
  {N | ∃ (F : Type) (_ : Group F) (_ : Finite F), Nat.card F < Nat.card S ∧
    ∃ (q : G →* F) (y : F), (ev q y).ker = N}

omit [Group S] in
theorem small_finite [Group.FG G] [Finite S] : (smaller G S).Finite := by
  classical
  letI := finite_hom (G := G) (F := Equiv.Perm S)
  let k : (G →* Equiv.Perm S) × Equiv.Perm S → Subgroup (P G) :=
    fun w => (ev w.1 w.2).ker
  apply (Set.finite_range k).subset
  rintro N ⟨F,g,t,h,q,y,rfl⟩
  obtain ⟨e,he⟩ := perm_model h.le
  refine ⟨(e.comp q,e y),?_⟩
  change (ev (e.comp q) (e y)).ker = _
  rw [← natural]
  ext w
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,map_eq_one_iff e he]

structure Selection (E : Set (G →* S)) : Prop where
  onto : ∀ q ∈ E, Surjective q
  closed : ∀ q ∈ E, ∀ e : S ≃* S, e.toMonoidHom.comp q ∈ E

def keep (E : Set (G →* S)) : Set (Subgroup (P G)) :=
  smaller G S ∪ {N | ∃ (q : G →* S) (y : S), (q ∉ E ∨ y ≠ 1) ∧ (ev q y).ker = N}

theorem keep_finite [Group.FG G] [Finite S] (E : Set (G →* S)) : (keep E).Finite := by
  letI := finite_hom (G := G) (F := S)
  refine small_finite.union ((Set.finite_range
    (fun w : (G →* S) × S => (ev w.1 w.2).ker)).subset ?_)
  rintro N ⟨q,y,_,rfl⟩
  exact ⟨(q,y),rfl⟩

theorem keep_normal (E : Set (G →* S)) : ∀ N ∈ keep E, N.Normal := by
  rintro N (⟨F,g,t,_,q,y,rfl⟩|⟨q,y,_,rfl⟩) <;> infer_instance

variable [IsSimpleGroup S] (ha : Nonabelian S)

include ha in
theorem full {q : G →* S} (hq : Surjective q) (s : S) :
    ∃ x ∈ derivedSeries G 1, q x = s := by
  have e : (derivedSeries G 1).map q = ⊤ := by
    rw [map_derivedSeries_eq hq]
    exact perfect ha
  exact (show s ∈ (derivedSeries G 1).map q from e.symm ▸ mem_top s)

include ha in
theorem ev_onto {q : G →* S} (hq : Surjective q) (y : S) : Surjective (ev q y) := by
  intro s
  obtain ⟨x,hx,rfl⟩ := full ha hq s
  exact ⟨FreeGroup.of (some (⟨x,hx⟩ : Co G)),coeff_ev _ _ _⟩

/- Two maps agreeing on G' agree everywhere if one maps G' onto a
centerless group. No splitting of the exponent homomorphism is needed. -/
include ha in
theorem determine (p q : G →* S) (hq : Surjective q)
    (h : ∀ x ∈ derivedSeries G 1, p x = q x) : p = q := by
  apply MonoidHom.ext
  intro g
  have hc : (q g)⁻¹ * p g ∈ center S := by
    apply mem_center_iff.mpr
    intro s
    obtain ⟨x,hx,rfl⟩ := full ha hq s
    have t := h _ ((derivedSeries_normal G 1).conj_mem x hx g)
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,h x hx] at t
    calc
      _ = (q g)⁻¹ * (q g * q x * (q g)⁻¹) * p g := by group
      _ = _ := by rw [← t]; group
  rw [centerless ha,mem_bot,inv_mul_eq_one] at hc
  exact hc.symm

include ha in
theorem detected [Finite S] (p q : G →* S) (y : S) (hq : Surjective q)
    (h : (ev p y).ker ≤ (ev q 1).ker) :
    y = 1 ∧ ∃ e : S ≃* S, p = e.toMonoidHom.comp q := by
  obtain ⟨e,t⟩ := automorphism _ _ h (ev_onto ha hq 1)
  refine ⟨by simpa using t (FreeGroup.of none),e,?_⟩
  apply determine ha _ _ (e.surjective.comp hq)
  intro x hx
  simpa using t (FreeGroup.of (some (⟨x,hx⟩ : Co G)))

include ha in
theorem avoid [Finite S] {E : Set (G →* S)} (sel : Selection E) (q : G →* S) (hq : q ∈ E) :
    ∀ N ∈ keep E, ¬ N ≤ (ev q 1).ker := by
  rintro N (⟨F,g,t,lt,p,y,rfl⟩|⟨p,y,exc,rfl⟩) h
  · exact (not_le_of_lt lt) (Interp.size _ _ h (ev_onto ha (sel.onto _ hq) 1))
  obtain ⟨rfl,e,rfl⟩ := detected ha p q y (sel.onto q hq) h
  exact exc.elim (fun bad => bad (sel.closed _ hq e)) (fun bad => bad rfl)

end BK.Prescribe
