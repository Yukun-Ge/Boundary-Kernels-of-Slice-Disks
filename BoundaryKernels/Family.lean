import BoundaryKernels.Height

/-! A stable separation theorem for the modules of Section 4.
The two stabilizations may be unrelated. The coefficient automorphism
allows a change of variable, in particular t ↦ t⁻¹. -/
namespace BK.Height
variable {R B A X Y : Type} [CommRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

theorem transport (i : B →ₗ[R] X) (j : B →ₗ[R] Y) (σ : R ≃+* R)
    (e : X ≃+ Y) (sm : ∀ (a : R) x, e (a • x) = σ a • e x) (pres : ∀ b, ∃ b', e (i b) = j b') (n : ℕ) :
    Reaches i n → Reaches j n := by
  rintro ⟨q,hq,b,hb,ht,x,hx⟩
  obtain ⟨d,hd⟩ := pres b
  refine ⟨σ q,Irreducible.map σ hq,d,?_,?_,e x,?_⟩
  · rw [← hd]
    exact fun h => hb (e.injective (h.trans (map_zero e).symm))
  · rw [← hd]
    have h := congrArg e ht
    rw [sm, map_zero] at h
    exact h
  · rw [← hd, hx, sm, map_pow]

/-- With u = 1-t this verifies the right-hand side of (8) stays nonzero. -/
theorem rescale (i : B →ₗ[R] A) (b : B) (p u : R) (hu : IsCoprime p u)
    (hb : i b ≠ 0) (hy : p • i b = 0) :
    i (u • b) ≠ 0 ∧ p • i (u • b) = 0 := by
  rw [map_smul]
  constructor
  · intro he
    obtain ⟨v,w,hw⟩ := hu
    apply hb
    calc
      i b = (1:R) • i b := (one_smul _ _).symm
      _ = (v*p+w*u) • i b := by rw [hw]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, hy, he, smul_zero, smul_zero, add_zero]
  · rw [smul_comm,hy,smul_zero]

variable [IsDomain R] [IsBezout R]

/-- Choose k strictly above both the initial height h and the other
index l. Even after arbitrary split enlargements of both ambient modules,
there is no semilinear equivalence carrying the first image into the second. -/
theorem separate (i : B →ₗ[R] A) (b : B) (p : R) (hp : Irreducible p)
    (hy : p • i b = 0) (hb : i b ≠ 0) {h : ℕ} (hi : Exact i h)
    {k l : ℕ} (hk : h < k) (hl : l < k)
    (j : Plus p k (i b) →ₗ[R] X) (r : X →ₗ[R] Plus p k (i b))
    (hj : Function.LeftInverse r j)
    (j' : Plus p l (i b) →ₗ[R] Y) (r' : Y →ₗ[R] Plus p l (i b))
    (hj' : Function.LeftInverse r' j')
    (σ : R ≃+* R) (e : X ≃+ Y) (sm : ∀ (a : R) x, e (a • x) = σ a • e x) :
    ¬ (∀ a, ∃ a', e (j (up p k (i b) (i a))) = j' (up p l (i b) (i a'))) := by
  intro he
  have t := transport (j.comp ((up p k (i b)).comp i))
    (j'.comp ((up p l (i b)).comp i)) σ e sm he k
  rw [split _ j r hj, split _ j' r' hj', exact_max p k i b hp hy hb hi k,
      exact_max p l i b hp hy hb hi k] at t
  exact (not_le.mpr (max_lt hl hk)) (t (le_max_left _ _))

end BK.Height
