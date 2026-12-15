import BoundaryKernels.Realization

/-! A concrete model for the normalized Alexander module of a group with meridian.
The generators are the values of a crossed homomorphism, normalized at m. -/
noncomputable section
namespace BK.Aff
open Prescribe
variable {G H : Type} [Group G] [CommGroup H] {m : G} {R A : Type}
  [CommRing R] [AddCommGroup A] [Module R A] {t : Rˣ} {ρ : G →* Aff R A}

theorem cyclic (M : Meridian m) (p q : G →* H) (h : p m = q m) : p = q := by
  have eq : Subgroup.normalClosure {m} ≤ (p/q).ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff,SetLike.mem_coe,MonoidHom.mem_ker,MonoidHom.div_apply,div_eq_one]
    exact h
  rw [M.generates] at eq
  exact MonoidHom.ext fun a => div_eq_one.mp (eq (Subgroup.mem_top a))

theorem slope_eq (M : Meridian m) (h : ρ m = scale t) :
    slope.comp ρ = (mer t).comp M.wind := by
  apply cyclic M
  rw [MonoidHom.comp_apply,h,MonoidHom.comp_apply,M.unit]
  exact (zpow_one t).symm

lemma formula (q : G →* Aff R A) (a b : G) :
    (q (a*b)).v = (q a).v + (↑(q a).u:R) • (q b).v := by rw [map_mul]; rfl

def letters (m : G) (s : G →* Rˣ) : Set (G →₀ R) :=
  {Finsupp.single m 1} ∪
   Set.range fun x : G × G => Finsupp.single (x.1*x.2) 1 -
    (Finsupp.single x.1 1 + (s x.1:R) • Finsupp.single x.2 1)

variable (M : Meridian m) (t : Rˣ)
def relations : Submodule R (G →₀ R) := Submodule.span R (letters m ((mer t).comp M.wind))

abbrev Canon := (G →₀ R) ⧸ relations M t
def token (a : G) : Canon M t := (relations M t).mkQ (Finsupp.single a 1)

lemma token_base : token M t m = 0 := by
  rw [token,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl rfl)

lemma token_mul (a b : G) : token M t (a*b) =
    token M t a + (↑(mer t (M.wind a)):R) • token M t b := by
  rw [token,token,token,←map_smul,←map_add,←sub_eq_zero,←map_sub,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨(a,b),rfl⟩)

def universal : G →* Aff R (Canon M t) where
  toFun a := ⟨token M t a,mer t (M.wind a)⟩
  map_one' := by
    apply ext
    · have h := token_mul M t 1 1
      rw [map_one,map_one,Units.val_one,one_smul,one_mul] at h
      exact (add_left_cancel (h.symm.trans (add_zero _).symm))
    · exact map_one ((mer t).comp M.wind)
  map_mul' a b := ext (token_mul M t a b) (map_mul ((mer t).comp M.wind) a b)

theorem represents : Represents m t (universal M t) := by
  constructor
  · apply ext (token_base M t)
    change mer t (M.wind m) = t
    rw [M.unit]; exact zpow_one t
  intro D _ _ q hq
  let g := Finsupp.linearCombination R (fun a => (q a).v)
  have hs := slope_eq M hq
  have hg : relations M t ≤ LinearMap.ker g := by
    rw [relations,Submodule.span_le]
    rintro _ (h|⟨⟨a,b⟩,rfl⟩)
    · rw [Set.mem_singleton_iff] at h
      subst h
      simp [g,hq]
      rfl
    · rw [SetLike.mem_coe, LinearMap.mem_ker,map_sub,map_add,map_smul]
      simp only [g,Finsupp.linearCombination_single, one_smul, formula,←hs]
      exact sub_self _
  let f := (relations M t).liftQ g hg
  have hf (a : G) : f (token M t a) = (q a).v := by simp [f,token,g]
  refine ⟨f,?_,?_⟩
  · apply MonoidHom.ext
    intro a
    exact ext (hf a) (DFunLike.congr_fun hs.symm a)
  · intro l hl
    have h : l.comp (relations M t).mkQ = f.comp (relations M t).mkQ := by
      apply Finsupp.lhom_ext
      intro a s
      have hl' : l (token M t a) = (q a).v :=
        congrArg (fun ψ : G →* Aff R D => (ψ a).v) hl
      have sing : Finsupp.single a s = s • Finsupp.single a (1:R) := by simp
      rw [sing,map_smul,map_smul]
      exact congrArg (s • ·) (hl'.trans (hf a).symm)
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := (relations M t).mkQ_surjective x
    exact DFunLike.congr_fun h w

theorem Represents.ext {m : G} {t : Rˣ} (h : Represents m t ρ)
    {D : Type} [AddCommGroup D] [Module R D] {f g : A →ₗ[R] D}
    (he : ∀ x, f (ρ x).v = g (ρ x).v) : f = g := by
  have u := h.2 D ((linear g).comp ρ) (by rw [MonoidHom.comp_apply,h.1,base])
  exact u.unique (MonoidHom.ext (fun a => Aff.ext (he a) rfl)) rfl

theorem spans {m : G} {t : Rˣ} (h : Represents m t ρ) :
    Submodule.span R (Set.range fun x => (ρ x).v) = ⊤ := by
  let S := Submodule.span R (Set.range fun x => (ρ x).v)
  have he : S.mkQ = 0 := by
    apply h.ext
    intro x
    rw [Submodule.mkQ_apply,LinearMap.zero_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨x,rfl⟩
  exact top_unique fun x _ => (Submodule.Quotient.mk_eq_zero S).mp
    (show S.mkQ x = 0 by rw [he];rfl)

end BK.Aff
