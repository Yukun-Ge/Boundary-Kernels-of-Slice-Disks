import BoundaryKernels.Canonical
import BoundaryKernels.Detection
import BoundaryKernels.V9Finite
import Mathlib.GroupTheory.Solvable

/-! Finite affine groups suffice. Lifting an extension recovers its prescribed
slope from the meridian, while keeping the finite translation group. -/
noncomputable section
namespace BK.V9
open Aff Prescribe

variable {B G : Type} [Group B] [Group G] {b : B} {m : G}
  {R S A D : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]

def Vanishes (i : B →* G) : Prop :=
  ∀ (F : Type) [Group F] [Finite F], derivedSeries F 2 = ⊥ → defect i F = 0

theorem positive [Group.FG B] {i : B →* G} {F : Type} [Group F] [Finite F]
    (h : Blocked i F) : 0 < defect i F := by
  obtain ⟨s,hs⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG B))
  letI : Finite (B →* F) := Finite.of_injective (fun f : B →* F => fun x : ↥s => f x)
    (fun _ _ e => MonoidHom.eq_of_eqOn_denseM hs (fun x hx => congrFun e ⟨x,hx⟩))
  obtain ⟨f,hf⟩ := h
  haveI : Nonempty (Failures i F) := ⟨⟨f,hf⟩⟩
  letI : Finite (Failures i F) := by unfold Failures; infer_instance
  exact Nat.card_pos

theorem meta_affine (R D : Type) [CommRing R] [AddCommGroup D] [Module R D] :
    derivedSeries (Aff R D) 2 = ⊥ := by
  have le : derivedSeries (Aff R D) 1 ≤ (slope (R := R) (A := D)).ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  apply le_bot_iff.mp
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm]
  have ux : x.u = 1 := le hx
  have uy : y.u = 1 := le hy
  apply Aff.ext _ (mul_comm x.u y.u)
  change x.v + (x.u : R) • y.v = y.v + (y.u : R) • x.v
  rw [ux,uy,Units.val_one,one_smul,one_smul,add_comm]

theorem finite_affine [Finite R] [Finite D] : Finite (Aff R D) :=
  Finite.of_injective (fun a : Aff R D => (a.v,a.u))
    (fun _ _ e => Aff.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

section Scalars
variable (S) [Algebra R S] [Module S D] [IsScalarTower R S D]

def unitMap : Rˣ →* Sˣ := Units.map (algebraMap R S).toMonoidHom

def changeRing (l : A →ₗ[R] D) : Aff R A →* Aff S D where
  toFun x := ⟨l x.v,unitMap S x.u⟩
  map_one' := Aff.ext (map_zero l) (map_one (unitMap S))
  map_mul' x y := by
    apply Aff.ext _ (map_mul (unitMap S) x.u y.u)
    change l (x.v + (x.u : R) • y.v) = l x.v + algebraMap R S (x.u : R) • l y.v
    rw [map_add,map_smul,IsScalarTower.algebraMap_smul]

theorem change_scale (l : A →ₗ[R] D) (s : Rˣ) :
    changeRing S l (scale s) = scale (unitMap S s) := Aff.ext (map_zero l) rfl

/-- Recover a prescribed slope for a normalized representation. -/
def recover (M : Meridian m) (a : G →* Rˣ) (q : G →* Aff S D)
    (hq : q m = scale (unitMap S (a m))) : G →* Aff R D where
  toFun g := ⟨(q g).v,a g⟩
  map_one' := Aff.ext (by rw [map_one];rfl) (map_one a)
  map_mul' x y := by
    have eq := Aff.cyclic M (slope.comp q) ((unitMap S).comp a)
      (by rw [MonoidHom.comp_apply,hq];rfl)
    have u : (q x).u = unitMap S (a x) := DFunLike.congr_fun eq x
    apply Aff.ext _ (map_mul a x y)
    change (q (x*y)).v = (q x).v + (a x : R) • (q y).v
    rw [Aff.formula,u]
    exact congrArg ((q x).v + ·) (IsScalarTower.algebraMap_smul S (a x : R) (q y).v)

/-- Only the target over S must be finite. A compatible slope on G is given. -/
theorem extend [Group.FG B] [Finite S] [Finite D]
    {i : B →* G} (z : Vanishes i) (M : Meridian m) (hb : i b = m)
    (a : G →* Rˣ) (p : B →* Aff R D) (hp : p b = scale (a m))
    (hu : ∀ x, (p x).u = a (i x)) (hk : i.ker ≤ p.ker) :
    ∃ q : G →* Aff R D, q m = scale (a m) ∧ q.comp i = p := by
  classical
  letI := finite_affine (R := S) (D := D)
  let red := changeRing S (LinearMap.id : D →ₗ[R] D)
  obtain ⟨g,hg⟩ : Extends i (red.comp p) := by
    by_contra h
    have block : Blocked i (Aff S D) :=
      ⟨red.comp p,fun x hx => by
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,show p x = 1 from hk hx,map_one],h⟩
    exact (Nat.ne_of_gt (positive block)) (z _ (meta_affine S D))
  have e (x : B) : g (i x) = red (p x) := DFunLike.congr_fun hg x
  have gm : g m = scale (unitMap S (a m)) := by
    rw [← hb,e,hp,hb]
    exact change_scale S _ _
  let q := recover S M a g gm
  have eq : q.comp i = p :=
    MonoidHom.ext fun x => Aff.ext (congrArg (fun a : Aff S D => a.v) (e x)) (hu x).symm
  exact ⟨q,by rw [← hb,show q (i b) = p b from DFunLike.congr_fun eq b,hp,hb],eq⟩

end Scalars
end BK.V9
