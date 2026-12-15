import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace BK.Height
open Module
/-- Linear algebra in Lemma 4.1. The exact sequence and the dimensions from
duality are explicit inputs. No manifold duality or homology is inferred here. -/
theorem half {K U V W X Y : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K U] [FiniteDimensional K V]
    [FiniteDimensional K W] [FiniteDimensional K X]
    (a : U →ₗ[K] V) (b : V →ₗ[K] W) (i : W →ₗ[K] X) (d : X →ₗ[K] Y)
    (ha : Function.Injective a) (hab : (LinearMap.range a) = (LinearMap.ker b)) (hbi : (LinearMap.range b) = (LinearMap.ker i))
    (hid : (LinearMap.range i) = (LinearMap.ker d)) (hd : Function.Surjective d)
    (hu : finrank K U = finrank K Y) (hv : finrank K V = finrank K X) :
    finrank K (LinearMap.range i) = finrank K (LinearMap.ker i) ∧ 2 * finrank K (LinearMap.range i) = finrank K W := by
  have A := a.finrank_range_add_finrank_ker
  have B := b.finrank_range_add_finrank_ker
  have C := i.finrank_range_add_finrank_ker
  have D := d.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr ha,finrank_bot,hab] at A
  rw [hbi] at B
  rw [LinearMap.range_eq_top.mpr hd,finrank_top,←hid] at D
  omega
end BK.Height
