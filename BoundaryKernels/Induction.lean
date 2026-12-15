import BoundaryKernels.Exponent
import BoundaryKernels.Obstruction

namespace BK
open Prescribe
variable {G H B C : Type} [Group G] [Group H] [Group B] [Group C] {m : G} {n : H}

theorem StableIso.retracts {i : B →* G} {j : C →* H} (h : StableIso i j m n) :
    ∃ (a : B ≃* C) (f : G →* H) (g : H →* G),
      (∀ b, f (i b) = j (a b)) ∧ (∀ c, g (j c) = i (a.symm c)) := by
  obtain ⟨S,T,gS,gT,s,t,a,b,hb⟩ := h
  refine ⟨a,(t.retract n).comp (b.toMonoidHom.comp (s.includeOld m)),
    (s.retract m).comp (b.symm.toMonoidHom.comp (t.includeOld n)),?_,?_⟩
  · intro u
    change t.retract n (b (s.stabilize m i u)) = _
    rw [hb]
    rfl
  · intro u
    change s.retract m (b.symm (t.stabilize n j u)) = _
    have e := hb (a.symm u)
    rw [a.apply_symm_apply] at e
    rw [←e,b.symm_apply_apply]
    rfl

namespace Aff
variable {R A D V : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] [AddCommGroup V] [Module R V]
  {t : Rˣ} {ρ : G →* Aff R A} {η : H →* Aff R D}

theorem factor (M : Meridian m) (N : Meridian n) (f : G →* H) (x : G) :
    N.wind (f x) = mer (N.wind (f m)) (M.wind x) := by
  have h : N.wind.comp f = (mer (N.wind (f m))).comp M.wind := by
    apply cyclic M
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,M.unit]
    exact (zpow_one _).symm
  exact DFunLike.congr_fun h x

theorem degree (M : Meridian m) (N : Meridian n) (f : G →* H) (g : H →* G)
    (h : g (f m) = m) :
    ((N.wind (f m)).toAdd = 1 ∧ (M.wind (g n)).toAdd = 1) ∨
    ((N.wind (f m)).toAdd = -1 ∧ (M.wind (g n)).toAdd = -1) := by
  apply Int.mul_eq_one_iff_eq_one_or_neg_one.mp
  have e := factor N M g (f m)
  rw [h,M.unit] at e
  have e' := congrArg Multiplicative.toAdd e
  simpa [mer] using e'.symm

theorem functor (M : Meridian m) (N : Meridian n) (f : G →* H)
    (h : Represents m t ρ) (h' : Represents n t η)
    (σ : R ≃+* R) (hs : σ (t:R) = (↑(mer t (N.wind (f m))):R)) :
    ∃ L : A →+ D, (∀ (s : R) a, L (s • a) = σ s • L a) ∧
      ∀ x, M.wind x = 1 → L (ρ x).v = (η (f x)).v := by
  have sm : ∀ (g a : G), M.wind a = 1 →
      (η (f (g*a*g⁻¹))).v = σ (↑(mer t (M.wind g)):R) • (η (f a)).v := by
    intro g a ha
    have hf : N.wind (f a) = 1 := by rw [factor M N,ha,map_one]
    rw [map_mul f,map_mul f,map_inv f,conjugate N h'.1 _ _ hf,factor M N f g]
    have hu : (Units.map σ.toMonoidHom).comp ((mer t).comp M.wind) =
        (mer t).comp (N.wind.comp f) := by
      apply cyclic M
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,M.unit,
        show mer t (Multiplicative.ofAdd (1:ℤ)) = t from zpow_one _]
      exact Units.ext hs
    rw [←factor M N f g]
    exact congrArg (fun u : Rˣ => (u:R) • (η (f a)).v) (DFunLike.congr_fun hu.symm g)
  have add : ∀ a b, M.wind a = 1 → M.wind b = 1 →
      (η (f (a*b))).v = (η (f a)).v + (η (f b)).v := by
    intro a b ha _
    have hu : (η (f a)).u = mer t (N.wind (f a)) := DFunLike.congr_fun (slope_eq N h'.1) _
    rw [map_mul,formula,hu,factor M N,ha,map_one,map_one,Units.val_one,one_smul]
  let w : G → D := fun a => (η (f a)).v
  let dmod : Module R D := Module.compHom D σ.toRingHom
  have hu := @kernel_universal G _ m R A D _ _ _ _ dmod t ρ M h
    w add sm
  obtain ⟨L,hL,_⟩ := hu
  exact ⟨L.toAddMonoidHom,fun s a => map_smul L s a,hL⟩

theorem in_range {I : V →ₗ[R] A} {i : B →* G} {β : B →* Aff R V}
    (hi : ρ.comp i = (linear I).comp β) (a : B) : (ρ (i a)).v ∈ LinearMap.range I :=
  ⟨(β a).v,congrArg (fun q : B →* Aff R A => (q a).v) hi.symm⟩

theorem all_in {i : B →* G} {I : V →ₗ[R] A} {β : B →* Aff R V}
    {b : B} (M : Meridian b) (hβ : Represents b t β) (hi : ρ.comp i = (linear I).comp β)
    {P : A → Prop} (ha : ∀ a a', P a → P a' → P (a+a')) (hz : P 0)
    (hs : ∀ (s : R) a, P a → P (s • a))
    (hp : ∀ x, M.wind x = 1 → P (ρ (i x)).v) (v : V) : P (I v) := by
  have hv : v ∈ Submodule.span R (Set.range fun x => (β x).v) := by
    rw [spans hβ]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    change P (I (β x).v)
    rw [←same M hβ.1 x]
    have eq : I (β (cut M x)).v = (ρ (i (cut M x))).v :=
      congrArg (fun q : B →* Aff R A => (q (cut M x)).v) hi.symm
    rw [eq]
    exact hp _ (neutral M x)
  | zero => rwa [map_zero]
  | add a b _ _ ha' hb' => rw [map_add];exact ha _ _ ha' hb'
  | smul c v _ h => rw [map_smul];exact hs _ _ h

end Aff
end BK
