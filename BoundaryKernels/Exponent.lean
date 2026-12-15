import BoundaryKernels.Canonical

namespace BK
open Prescribe
variable {G H : Type} [Group G] [Group H] {m : G}

namespace Forward
/-- The ordered attachment again has a normally generating meridian. -/
theorem meridian (M : Meridian m) (b : G) (c : ℕ → ℤ) (r : ℕ) (d : ℤ) :
    Nonempty (Meridian (j m c r d b m)) := by
  have eq : relation c r d (M.wind m) (M.wind b) (M.wind m) = 1 := by
    rw [relation,mul_right_comm,mul_inv_cancel_right,mul_inv_cancel]
  obtain ⟨W,hW,_⟩ := extend m c r d b M.wind _ eq
  let J := j m c r d b
  let X := newX m c r d b
  refine ⟨⟨W,(DFunLike.congr_fun hW m).trans M.unit,?_⟩⟩
  let N := Subgroup.normalClosure {J m}
  let q := QuotientGroup.mk' N
  have hm : q (J m) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hj : Subgroup.normalClosure {m} ≤ (q.comp J).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hm)
  rw [M.generates] at hj
  have hx : q X = 1 := by
    have h := congrArg q (constraint m c r d b)
    rw [map_relation,map_one,relation,inv_eq_one.mpr hm,mul_one,mul_inv_cancel_right] at h
    exact h
  have he : q = 1 := agree m c r d b
    (MonoidHom.ext fun a => hj (Subgroup.mem_top a)) hx
  exact top_unique fun a _ => (QuotientGroup.eq_one_iff _).mp
    (show q a = 1 by rw [he];rfl)
end Forward

namespace Aff
variable {R A D : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] {t : Rˣ} {ρ : G →* Aff R A}

def cut (M : Meridian m) (x : G) := x * (mer m (M.wind x))⁻¹

theorem neutral (M : Meridian m) (x : G) : M.wind (cut M x) = 1 := by
  have hm := Sphere.mer_section (⟨m,M.wind,M.unit⟩ : Sphere G) (M.wind x)
  rw [cut,map_mul,map_inv,show M.wind (mer m (M.wind x)) = _ from hm,mul_inv_cancel]

theorem cut_mul (M : Meridian m) (x y : G) :
    cut M (x*y) = (x * cut M y * x⁻¹) * cut M x := by
  rw [cut,cut,cut,map_mul,map_mul]
  group

theorem same (M : Meridian m) (h : ρ m = scale t) (x : G) : (ρ (cut M x)).v = (ρ x).v := by
  rw [cut,formula,map_inv]
  have hz : (ρ (mer m (M.wind x)))⁻¹ = scale ((mer t (M.wind x))⁻¹) := by
    change (ρ (m ^ (M.wind x).toAdd))⁻¹ = scale ((t ^ (M.wind x).toAdd)⁻¹)
    rw [map_zpow,h,map_inv,map_zpow]
  rw [hz]
  change (ρ x).v + _ • (0:A) = _
  rw [smul_zero,add_zero]

theorem conjugate (M : Meridian m) (h : ρ m = scale t) (g a : G) (ha : M.wind a = 1) :
    (ρ (g*a*g⁻¹)).v = (↑(mer t (M.wind g)):R) • (ρ a).v := by
  have hu : ∀ x, (ρ x).u = mer t (M.wind x) :=
    fun x => DFunLike.congr_fun (slope_eq M h) x
  have hz : (ρ g).v + (↑(mer t (M.wind g)):R) • (ρ g⁻¹).v = 0 := by
    rw [←hu,←formula,mul_inv_cancel,map_one]; rfl
  rw [formula,formula,hu,hu,map_mul,ha,mul_one,add_right_comm,hz,zero_add]

/-- Equivalence with the abelianization of the exponent kernel, with scalar
coefficients extended along the chosen t. Additivity and the deck action are
the only relations required on exponent-zero elements. -/
theorem kernel_universal (M : Meridian m) (h : Represents m t ρ) (w : G → D)
    (add : ∀ a b, M.wind a = 1 → M.wind b = 1 → w (a*b) = w a + w b)
    (deck : ∀ g a, M.wind a = 1 → w (g*a*g⁻¹) = (↑(mer t (M.wind g)):R) • w a) :
    ∃! L : A →ₗ[R] D, ∀ x, M.wind x = 1 → L (ρ x).v = w x := by
  have hz : w 1 = 0 := by simpa using (add 1 1 (map_one _) (map_one _)).symm
  let p : G →* Aff R D :=
    { toFun := fun x => ⟨w (cut M x),mer t (M.wind x)⟩
      map_one' := ext (show w (cut M 1) = 0 by simp [cut,hz]) (map_one ((mer t).comp M.wind))
      map_mul' := fun x y => ext (by
        change w (cut M (x*y)) = w (cut M x) + (↑(mer t (M.wind x)):R) • w (cut M y)
        rw [cut_mul,add _ _ _ (neutral M x),deck _ _ (neutral M y),add_comm]
        rw [map_mul,map_inv,map_mul,neutral,mul_one,mul_inv_cancel])
        (map_mul ((mer t).comp M.wind) x y) }
  have hm : p m = scale t := by
    have hcut : cut M m = 1 := by
      rw [cut,M.unit,show mer m (Multiplicative.ofAdd (1:ℤ)) = m from zpow_one _,mul_inv_cancel]
    exact ext (show w (cut M m) = 0 by rw [hcut,hz])
      (show mer t (M.wind m) = t by rw [M.unit];exact zpow_one _)
  obtain ⟨L,hL,_⟩ := h.2 D p hm
  have ok : ∀ x, M.wind x = 1 → L (ρ x).v = w x := by
    intro x hx
    have e : L (ρ x).v = w (cut M x) :=
      congrArg (fun q : G →* Aff R D => (q x).v) hL
    simpa [cut,hx] using e
  refine ⟨L,ok,fun L' hL' => h.ext fun x => ?_⟩
  rw [←same M h.1 x,hL' _ (neutral M x),ok _ (neutral M x)]
end Aff
end BK
