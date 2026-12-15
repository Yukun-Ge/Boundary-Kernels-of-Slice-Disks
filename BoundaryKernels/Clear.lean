import BoundaryKernels.Laurent

namespace BK.Rational
open LaurentPolynomial Aff Prescribe
attribute [local instance] pid
variable {B G V A : Type} [Group B] [Group G] [AddCommGroup V] [Module L V]
  [AddCommGroup A] [Module L A] {b : B} {β : B →* Aff L V}

theorem comm (K : Meridian b) (x : B) (h : K.wind x = 1) : x ∈ commutator B := by
  have he : (Abelianization.of : B →* Abelianization B) =
      (mer (Abelianization.of b)).comp K.wind :=
    cyclic K _ _ (by rw [MonoidHom.comp_apply,K.unit]; exact (zpow_one _).symm)
  rw [←Abelianization.ker_of,MonoidHom.mem_ker,he,MonoidHom.comp_apply,h,map_one]

theorem power (n : ℤ) : (↑(t^n):L) = T n := by
  cases n with
  | ofNat k => simp [Units.val_pow_eq_pow_val,t,T_pow]
  | negSucc k =>
    rw [zpow_negSucc,←inv_pow,Units.val_pow_eq_pow_val]
    change (T (-1) : L) ^ (k+1) = _
    rw [T_pow];congr 1;omega

def Lifted (β : B →* Aff L V) (v : V) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧ ∃ x ∈ commutator B, (d:L) • v = (β x).v

lemma lift_add {v w : V} (hv : Lifted β v) (hw : Lifted β w) : Lifted β (v+w) := by
  obtain ⟨d,hd,x,hx,ex⟩ := hv
  obtain ⟨e,he,y,hy,ey⟩ := hw
  refine ⟨d*e,mul_ne_zero hd he,x^e*y^d,
    (commutator B).mul_mem ((commutator B).zpow_mem hx _) ((commutator B).zpow_mem hy _),?_⟩
  rw [map_mul,map_zpow,map_zpow,on_derived β hx,on_derived β hy,zshift,zshift,mul_shift]
  change _ = (e:L) • (β x).v + (d:L) • (β y).v
  rw [←ex,←ey,Int.cast_mul,smul_add,←mul_smul,←mul_smul,mul_comm (e:L)]

lemma lift_monomial (K : Meridian b) (hβ : Represents b t β)
    {v : V} (hv : Lifted β v) (n : ℤ) (r : ℚ) : Lifted β ((C r * T n : L) • v) := by
  obtain ⟨d,hd,x,hx,ex⟩ := hv
  let g := b^n
  have hg : K.wind g = Multiplicative.ofAdd n :=
    Sphere.mer_section (⟨b,K.wind,K.unit⟩ : Sphere B) (Multiplicative.ofAdd n)
  let y := g*x*g⁻¹
  have hy : y ∈ commutator B := (inferInstance : (commutator B).Normal).conj_mem _ hx _
  have ey : (β y).v = (T n:L) • (β x).v := by
    rw [show y = _ from rfl,conjugate K hβ.1 _ _ (K.zero ⟨x,hx⟩),hg,←power]; rfl
  refine ⟨(r.den:ℤ)*d,mul_ne_zero (by exact_mod_cast r.den_nz) hd,y^r.num,
    (commutator B).zpow_mem hy _,?_⟩
  rw [map_zpow,on_derived β hy,zshift]
  change _ = (r.num:L) • (β y).v
  have hc : (r.den:L)*C r = (r.num:L) := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (C : ℚ →+* L) r.den_mul_eq_num
  rw [ey,←ex,Int.cast_mul,Int.cast_natCast,←mul_smul,←mul_smul,←mul_smul]
  congr 1
  rw [←hc]; ring

/-- Clearing denominators uses only rational Laurent monomials and conjugation. -/
theorem clearing (K : Meridian b) (hβ : Represents b t β) (v : V) : Lifted β v := by
  have hz : Lifted β 0 := ⟨1,one_ne_zero,1,(commutator B).one_mem,by rw [smul_zero,map_one];rfl⟩
  have hv : v ∈ Submodule.span L (Set.range fun x => (β x).v) := by rw [spans hβ];trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨1,one_ne_zero,cut K x,comm K _ (neutral K x),by simp [same K hβ.1]⟩
  | zero => exact hz
  | add _ _ _ _ a b => exact lift_add a b
  | smul s w _ hw =>
    induction s using LaurentPolynomial.induction_on' with
    | add a d ha hd => rw [add_smul];exact lift_add ha hd
    | C_mul_T n r => exact lift_monomial K hβ hw n r

theorem nonzero_cast (d : ℤ) (hd : d ≠ 0) : IsUnit (d:L) := by
  have h : IsUnit (d:ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hd)
  simpa using h.map (C : ℚ →+* L)

open Polynomial in
theorem choose (K : Meridian b) (hβ : Represents b t β)
    {i : B →* G} {ρ : G →* Aff L A} {I : V →ₗ[L] A}
    (hi : ρ.comp i = (linear I).comp β) (hne : I ≠ 0) (D : ℤ[X])
    (h1 : IsUnit (D.eval 1)) (hD : ∀ v, specialize t D • I v = 0) :
    ∃ (a : B) (p : ℤ[X]), a ∈ commutator B ∧ (ρ (i a)).v ≠ 0 ∧ p.eval 1 = 1 ∧
      0 < p.natDegree ∧ Irreducible (specialize t p) ∧ specialize t p • (ρ (i a)).v = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, I v ≠ 0 := by
    by_contra! h;exact hne (LinearMap.ext h)
  have hn : specialize t D ≠ 0 := by
    rw [scalar, RingHom.comp_apply,algebraMap_eq_toLaurent,toLaurent_ne_zero]
    change D.map (Int.castRingHom ℚ) ≠ 0
    intro e
    have h : D = 0 := Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int (e.trans (Polynomial.map_zero _).symm)
    rw [h,eval_zero] at h1
    exact h1.ne_zero rfl
  obtain ⟨q,hq,w,hw,hw'⟩ := Height.socle I _ hn v hv (hD v)
  have hd : q ∣ specialize t D := by
    rw [hq.dvd_iff_not_isCoprime]
    intro hc
    exact (Height.rescale I w q _ hc hw hw').1 (by rw [map_smul,hD])
  obtain ⟨p,hp,hdeg,hp',s,hs⟩ := integral q hq D h1 hd
  obtain ⟨d,hd',a,ha,he⟩ := clearing K hβ w
  have eq : (ρ (i a)).v = (d:L) • I w := by
    rw [←map_smul,he]
    exact congrArg (fun φ : B →* Aff L A => (φ a).v) hi
  refine ⟨a,p,ha,?_,hp,hdeg,hp',?_⟩
  · rw [eq,ne_eq,(nonzero_cast d hd').smul_eq_zero];exact hw
  · rw [eq,smul_comm,hs,mul_comm,mul_smul,hw',smul_zero,smul_zero]
end BK.Rational
