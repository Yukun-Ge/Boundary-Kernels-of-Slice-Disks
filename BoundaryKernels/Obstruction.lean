import BoundaryKernels.Pushout
import BoundaryKernels.Embedding

/-! Extension from the boundary image, with arbitrary changes of boundary marking. -/
namespace BK
variable {B B' G H F S : Type} [Group B] [Group B'] [Group G] [Group H] [Group F] [Group S]

def Extends (i : B →* G) (ρ : B →* F) : Prop :=
  ∃ q : G →* F, q.comp i = ρ

/-- Nonemptiness of the difference of the two sets in Section 3.
For finite target and finitely generated B this says e_F > 0. -/
def Blocked (i : B →* G) (F : Type) [Group F] : Prop :=
  ∃ ρ : B →* F, i.ker ≤ ρ.ker ∧ ¬ Extends i ρ

lemma onto_unblocked (i : B →* G) (hi : Function.Surjective i) :
    ¬ Blocked i F := by
  rintro ⟨ρ,h,hno⟩
  let a : { f : B →* F // i.ker ≤ f.ker } := ⟨ρ,h⟩
  exact hno ⟨i.liftOfSurjective hi a,
    i.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hi) a⟩

namespace Sphere
variable (s : Sphere S) (m : G) (i : B →* G)

def stabilize : B →* s.SumGroup m := (s.includeOld m).comp i

lemma stabilize_kernel : (s.stabilize m i).ker = i.ker := by
  ext b
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    have t := congrArg (s.retract m) h
    rw [map_one] at t
    exact t
  · intro h
    rw [stabilize, MonoidHom.comp_apply, h, map_one]

lemma stabilize_extends (ρ : B →* F) :
    Extends (s.stabilize m i) ρ ↔ Extends i ρ := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q.comp (s.includeOld m),h⟩
  · rintro ⟨q,h⟩
    exact ⟨q.comp (s.retract m),h⟩

theorem stabilize_blocked : Blocked (s.stabilize m i) F ↔ Blocked i F := by
  simp only [Blocked, stabilize_kernel, stabilize_extends]

end Sphere

/-- Transport across an isomorphism of the two arrows. No marking is fixed. -/
theorem transport {i : B →* G} {k : B' →* H} (a : B ≃* B') (b : G ≃* H)
    (h : ∀ t, b (i t) = k (a t)) : Blocked i F → Blocked k F := by
  rintro ⟨ρ,hker,hno⟩
  refine ⟨ρ.comp a.symm.toMonoidHom, ?_, ?_⟩
  · intro t ht
    change k t = 1 at ht
    change ρ (a.symm t) = 1
    apply hker
    change i (a.symm t) = 1
    apply b.injective
    rw [h, a.apply_symm_apply, ht, map_one]
  · rintro ⟨q,hq⟩
    apply hno
    refine ⟨q.comp b.toMonoidHom, ?_⟩
    ext t
    change q (b (i t)) = ρ t
    rw [h]
    have w := DFunLike.congr_fun hq (a t)
    change q (k (a t)) = ρ (a.symm (a t)) at w
    rwa [a.symm_apply_apply] at w

/-- An algebraic proxy for the necessary isomorphism of boundary arrows
after possibly different local knots. The two isomorphisms need not preserve
meridians. Ruling out even these maps gives a stronger algebraic obstruction. -/
def StableIso (i : B →* G) (k : B' →* H) (m : G) (n : H) : Prop :=
  ∃ (S T : Type) (_ : Group S) (_ : Group T) (s : Sphere S) (t : Sphere T)
    (a : B ≃* B') (b : s.SumGroup m ≃* t.SumGroup n),
      ∀ u, b (s.stabilize m i u) = t.stabilize n k (a u)

theorem excludes_onto {i : B →* G} (h : Blocked i F) (k : B' →* H)
    (hk : Function.Surjective k) (m : G) (n : H) :
    ¬ StableIso i k m n := by
  rintro ⟨S,T,gS,gT,s,t,a,b,hb⟩
  have hs := (s.stabilize_blocked m i (F := F)).mpr h
  have ht := transport a b hb hs
  exact onto_unblocked k hk ((t.stabilize_blocked n k).mp ht)

namespace Attach
variable {C : Type} (w : Word C) (c : C → G) (m : G)

/-- Here surjectivity of the original boundary is essential. -/
theorem obstruct (i : B →* G) (hi : Function.Surjective i) (q : G →* F)
    (hker : ((j w c m).comp i).ker = i.ker)
    (h : ∀ X : F, rel w (fun a => q (c a)) (q m) X ≠ 1) :
    Blocked ((j w c m).comp i) F := by
  refine ⟨q.comp i, ?_, ?_⟩
  · rw [hker]
    intro t ht
    change i t = 1 at ht
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ht, map_one]
  · rintro ⟨f,hf⟩
    have hf' : f.comp (j w c m) = q := (MonoidHom.cancel_right hi).mp hf
    obtain ⟨X,hX⟩ := (extends_iff w c m q).mp ⟨f,hf'⟩
    exact h X hX

end Attach
end BK
