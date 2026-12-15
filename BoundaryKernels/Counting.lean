import BoundaryKernels.Witness
import Mathlib.Data.Fintype.Card

/-! Exact counts of *boundary homomorphisms*, not conjugacy classes. -/
namespace BK
variable {B G F : Type} [Group B] [Group G] [Group F]

def Failures (i : B →* G) (F : Type) [Group F] :=
  {ρ : B →* F // i.ker ≤ ρ.ker ∧ ¬ Extends i ρ}

noncomputable def defect (i : B →* G) (F : Type) [Group F] := Nat.card (Failures i F)

lemma defect_onto (i : B →* G) (hi : Function.Surjective i) : defect i F = 0 := by
  haveI : IsEmpty (Failures i F) :=
    ⟨fun a => onto_unblocked i hi (F := F) ⟨a.val,a.property⟩⟩
  simp [defect]

namespace Square

def sat (w : Word Bool) {F : Type} [Group F] (p : F × F) :=
  p.1 * p.2 * p.1 = p.2 * p.1 * p.2 ∧ ∀ X : F, rel w (letters p.1 p.2) p.1 X ≠ 1

instance (w : Word Bool) {F : Type} [Group F] [Fintype F] [DecidableEq F] (p : F × F) :
    Decidable (sat w p) := by unfold sat; infer_instance

variable (w : Word Bool)

lemma restrict_iff (q : T →* F) : Extends (boundary w) (q.comp old) ↔
    ∃ X : F, rel w (letters (q μ) (q ν)) (q μ) X = 1 := by
  rw [← map_letters]
  exact Iff.trans (show Extends (boundary w) (q.comp old) ↔
      ∃ f : Disk w →* F, f.comp (inc w) = q from
    ⟨fun ⟨f,h⟩ => ⟨f,(MonoidHom.cancel_right old_onto).mp h⟩,
     fun ⟨f,h⟩ => ⟨f,congrArg (fun r : T →* F => r.comp old) h⟩⟩)
    (Attach.extends_iff w c μ q)

def toFailure (p : {p : F × F // sat w p}) : Failures (boundary w) F := by
  let q := rep p.val.1 p.val.2 p.property.1
  refine ⟨q.comp old, ?_, ?_⟩
  · rw [same_kernel]
    intro t ht
    change old t = 1 at ht
    change q (old t) = 1
    rw [ht, map_one]
  · rw [restrict_iff]
    simp only [q, rep_mu, rep_nu]
    exact fun ⟨X,h⟩ => p.property.2 X h

theorem toFailure_bijective :
    Function.Bijective (toFailure (F := F) w) := by
  constructor
  · intro p p' h
    have h' := congrArg (fun a : Failures (boundary w) F => a.val) h
    change (rep p.val.1 p.val.2 p.property.1).comp old =
      (rep p'.val.1 p'.val.2 p'.property.1).comp old at h'
    rw [MonoidHom.cancel_right old_onto] at h'
    apply Subtype.ext
    exact Prod.ext (by simpa only [rep_mu] using DFunLike.congr_fun h' μ)
      (by simpa only [rep_nu] using DFunLike.congr_fun h' ν)
  · intro a
    let b : { ρ : Boundary →* F // old.ker ≤ ρ.ker } :=
      ⟨a.val, by rw [← same_kernel w]; exact a.property.1⟩
    let q := old.liftOfSurjective old_onto b
    have hq : q.comp old = a.val := old.liftOfRightInverse_comp _
      (Function.rightInverse_surjInv old_onto) b
    have hb : q μ * q ν * q μ = q ν * q μ * q ν := by
      simpa only [map_mul] using congrArg q relation
    have hf : ∀ X : F, rel w (letters (q μ) (q ν)) (q μ) X ≠ 1 := by
      intro X hX
      apply a.property.2
      rw [← hq, restrict_iff]
      exact ⟨X,hX⟩
    refine ⟨⟨(q μ,q ν),hb,hf⟩,?_⟩
    have he : rep (q μ) (q ν) hb = q := by
      apply PresentedGroup.ext
      intro t
      cases t
      · exact rep_mu _ _ _
      · exact rep_nu _ _ _
    apply Subtype.ext
    change (rep (q μ) (q ν) hb).comp old = a.val
    rw [he, hq]

theorem defect_eq [Fintype F] [DecidableEq F] :
    defect (boundary w) F = (Finset.univ.filter (sat (F := F) w)).card := by
  unfold defect
  rw [← Nat.card_congr (Equiv.ofBijective _ (toFailure_bijective w (F := F))),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

end Square
end BK
