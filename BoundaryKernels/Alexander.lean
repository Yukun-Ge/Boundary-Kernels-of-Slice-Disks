import BoundaryKernels.Derived

/-!
The integral Alexander data in group form. For a group G we take
A(G) = (G/G'')', with the conjugation action by the chosen meridian.
We prove compatibility of both the entire boundary homomorphism on
these groups and the meridian action. No rationalization is used.
-/
namespace BK
open Derived Subgroup
attribute [local instance] derivedSeries_normal

abbrev Alexander (G : Type) [Group G] := ↥(derivedSeries (DQ 2 G) 1)
variable {G H : Type} [Group G] [Group H]

def Amap (f : G →* H) : Alexander G →* Alexander H :=
  ((induce 2 f).restrict (derivedSeries _ 1)).codRestrict (derivedSeries _ 1)
    (fun a => map_derived (induce 2 f) a.property)

def deck (m : G) (a : Alexander G) : Alexander G :=
  ⟨π 2 G m * a.val * (π 2 G m)⁻¹,
    (derivedSeries_normal _ 1).conj_mem a.val a.property _⟩

theorem Amap_deck (f : G →* H) (m : G) (a : Alexander G) :
    Amap f (deck m a) = deck (f m) (Amap f a) := by
  apply Subtype.ext
  change induce 2 f (π 2 G m * a.val * (π 2 G m)⁻¹) =
    π 2 H (f m) * induce 2 f a.val * (π 2 H (f m))⁻¹
  rw [map_mul, map_mul, map_inv]
  rfl

theorem Amap_bijective (f : G →* H) (h : Function.Bijective (induce 2 f)) :
    Function.Bijective (Amap f) := by
  constructor
  · intro a b hab
    exact Subtype.ext (h.1 (congrArg Subtype.val hab))
  · intro b
    have hmem : b.val ∈ (derivedSeries (DQ 2 G) 1).map (induce 2 f) := by
      rw [map_derivedSeries_eq h.2]
      exact b.property
    obtain ⟨a,ha,hb⟩ := hmem
    exact ⟨⟨a,ha⟩, Subtype.ext hb⟩

namespace Square

lemma conjugate_meridians : ν = (μ*ν)*μ*(μ*ν)⁻¹ := by
  rw [relation, mul_assoc ν μ ν, mul_inv_cancel_right]

lemma in_derived (i : Bool) : c i ∈ derivedSeries T 1 := by
  have h := conj_diff ν μ (μ*ν) conjugate_meridians
  cases i
  · exact h
  · exact (derivedSeries_normal _ _).conj_mem _ h μ

lemma deep_comm : Deep 2 comm := by
  intro K g oldCoeffs z hc hz
  exact (derivedSeries K 2).mul_mem
    (commutator_mem_commutator (hz 0) (hc false))
    (commutator_mem_commutator (hc false) (hc true))

theorem metabelian : Function.Bijective (induce 2 (inc comm)) :=
  band_bijective 2 comm c μ deep_comm in_derived

theorem metabelian_boundary :
    (induce 2 (inc comm)).comp (induce 2 old) = induce 2 (boundary comm) := by
  apply (MonoidHom.cancel_right (onto 2 Boundary)).mp
  rfl

/-- Proposition 3.3 at the level of integral Alexander groups with
their specified automorphism. The intertwining holds for every element
of the boundary Alexander group, not only on a selected generator. -/
theorem alexander_map :
    ∃ e : Alexander T ≃* Alexander (Disk comm),
      (∀ a : Alexander Boundary, e (Amap old a) = Amap (boundary comm) a) ∧
      (∀ a : Alexander T, e (deck μ a) = deck (inc comm μ) (e a)) := by
  refine ⟨MulEquiv.ofBijective (Amap (inc comm)) (Amap_bijective _ metabelian), ?_,
    Amap_deck (inc comm) μ⟩
  intro a
  apply Subtype.ext
  exact DFunLike.congr_fun metabelian_boundary a.val

end Square
end BK
