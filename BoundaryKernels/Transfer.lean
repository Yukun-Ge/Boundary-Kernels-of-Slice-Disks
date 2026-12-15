import BoundaryKernels.GeneralCover
import BoundaryKernels.Detection
import BoundaryKernels.Unbounded

/-! Relating the chosen words and the literal maps of a covered trace. -/
noncomputable section
namespace BK.Geo.Grid
open Function Prescribe Monoid.Coprod Movie
variable {G B C : Type} [Group G] [Group B] {i : B →* G}

def cap (i : B →* G) : Attach.Pre B →* Attach.Pre G :=
  substitute (inl.comp i) Attach.fresh

theorem boundary_word (hi : Surjective i) (m : B) (w : Word (Co G)) :
    ∃ c : Co G → B, (∀ a, c a ∈ derivedSeries B 1) ∧
      (∀ a, i (c a) = letters G a) ∧
      cap i (Attach.raw w c m) = Attach.raw w (letters G) (i m) := by
  have h (a : Co G) : ∃ x ∈ derivedSeries B 1, i x = letters G a := by
    apply Subgroup.mem_map.mp
    rw [map_derivedSeries_eq hi]
    exact a.property
  choose c hc he using h
  refine ⟨c,hc,he,?_⟩
  rw [Attach.raw,Attach.raw,BK.map_rel,cap,fresh_value]
  simp only [substitute,lift_apply_inl,MonoidHom.comp_apply,he]

theorem ordered_word (i : B →* G) (m a : B) (c : ℕ → ℤ) (r : ℕ) (d : ℤ) :
    cap i (Forward.raw m c r d a) = Forward.raw (i m) c r d (i a) := by
  rw [Forward.raw,Forward.raw,Forward.map_relation,cap,fresh_value]
  rfl

section
variable {X Y R L P S : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace R] [TopologicalSpace L] [TopologicalSpace P] [Group S]
  {ι : C(X,Y)} {k : C(X,R)} {b : C(L,R)} {x : X}

theorem transfer {r : Attach.Pre (Pi1 (ι x))} (h : Geometry ι k b x P r) (F : Type) [Group F] :
    defect (induced (finish ι k b) x) F = defect ((old r).comp (induced ι x)) F ∧
    (Blocked (induced (finish ι k b) x) F ↔ Blocked ((old r).comp (induced ι x)) F) := by
  obtain ⟨e,he⟩ := general_cover h
  let E : Failures ((old r).comp (induced ι x)) F ≃ Failures (induced (finish ι k b) x) F :=
    failureEquiv (MulEquiv.refl _) e he
  refine ⟨Nat.card_congr E.symm,?_,?_⟩
  · rintro ⟨q,hq⟩
    exact ⟨(E.symm ⟨q,hq⟩).val,(E.symm ⟨q,hq⟩).property⟩
  · rintro ⟨q,hq⟩
    exact ⟨(E ⟨q,hq⟩).val,(E ⟨q,hq⟩).property⟩

theorem transfer_least {r : Attach.Pre (Pi1 (ι x))} (h : Geometry ι k b x P r)
    {n : ℕ} (hl : LeastOrder ((old r).comp (induced ι x)) n) :
    LeastOrder (induced (finish ι k b) x) n := by
  obtain ⟨⟨F,g,f,hn,hF⟩,hm⟩ := hl
  exact ⟨⟨F,g,f,hn,(transfer h F).2.mpr hF⟩,fun T _ _ ht e =>
    hm T ht ((transfer h T).2.mp e)⟩

/-- Transfer Theorem 5.2 to the induced map of the actual adjunction space.
The input Geometry, including its annulus, is displayed in the audit. -/
theorem covered_prescription {m : Pi1 (ι x)} {E : Set (Pi1 (ι x) →* S)}
    {d : ℕ} {w : Word (Co (Pi1 (ι x)))} (o : Outcome (induced ι x) m E d w)
    (h : Geometry ι k b x P (Attach.raw w (letters _ ) m)) :
    let j := induced (finish ι k b) x
    j.ker = (induced ι x).ker ∧
    (∀ q, Extends j (q.comp (induced ι x)) ↔ (q : Pi1 (ι x) →* S) ∉ E) ∧
    defect j S = Nat.card ↥E ∧ (E.Nonempty → LeastOrder j (Nat.card S)) := by
  exact ⟨general_kernel h o.injection,fun q => (extension_test h _).trans (o.prescribed q),
    (transfer h S).1.trans o.count,fun t => transfer_least h (o.least t)⟩
end
end BK.Geo.Grid
