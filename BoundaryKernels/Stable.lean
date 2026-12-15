import BoundaryKernels.Induction

namespace BK.Aff
open Prescribe Height
variable {G H B C : Type} [Group G] [Group H] [Group B] [Group C]
  {m : G} {n : H} {b : B}
  {R A D V W : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  {t : Rˣ} {ρ : G →* Aff R A} {η : H →* Aff R D} {β : B →* Aff R V} {γ : C →* Aff R W}
  {i : B →* G} {j : C →* H} {I : V →ₗ[R] A} {J : W →ₗ[R] D}

theorem compatible (K : Meridian b) (M : Meridian m) (hi : i b = m)
    (x : B) : M.wind (i x) = K.wind x := by
  have e : M.wind.comp i = K.wind := cyclic K _ _
    (by rw [MonoidHom.comp_apply,hi,M.unit,K.unit])
  exact DFunLike.congr_fun e x

theorem boundary_inverse (K : Meridian b) (M : Meridian m) (N : Meridian n)
    (hβ : Represents b t β) (hi : ρ.comp i = (linear I).comp β) (hb : i b = m)
    (f : G →* H) (g : H →* G) (hgf : ∀ x, g (f (i x)) = i x)
    (σ : R ≃+* R) (L : A →+ D) (Q : D →+ A)
    (hl : ∀ (s : R) a, L (s • a) = σ s • L a)
    (hq : ∀ (s : R) a, Q (s • a) = σ.symm s • Q a)
    (el : ∀ x, M.wind x = 1 → L (ρ x).v = (η (f x)).v)
    (eq : ∀ x, N.wind x = 1 → Q (η x).v = (ρ (g x)).v) :
    ∀ v, Q (L (I v)) = I v := by
  apply all_in K hβ hi (P:=fun a => Q (L a) = a)
  · intro a a' ha ha'; rw [map_add,map_add,ha,ha']
  · rw [map_zero,map_zero]
  · intro s a ha; rw [hl,hq,σ.symm_apply_apply,ha]
  · intro x hx
    have he := (compatible K M hb x).trans hx
    rw [el _ he,eq _ (by rw [factor M N f,he,map_one]),hgf]

theorem signs (M : Meridian m) (N : Meridian n) (f : G →* H) (g : H →* G)
    (h : g (f m) = m) (inv : R ≃+* R) (hinv : inv (t:R) = (↑t⁻¹:R)) :
    ∃ σ : R ≃+* R, σ (t:R) = (↑(mer t (N.wind (f m))):R) ∧
      σ.symm (t:R) = (↑(mer t (M.wind (g n))):R) := by
  rcases degree M N f g h with ⟨hf,hg⟩|⟨hf,hg⟩
  · exact ⟨RingEquiv.refl R,by simp [mer,hf],by simp [mer,hg]⟩
  · refine ⟨inv,by simpa [mer,hf] using hinv,?_⟩
    have hh : inv.toMulEquiv (t:R) = (↑t⁻¹:R) := hinv
    have hi : Units.map inv.toMonoidHom t = t⁻¹ := Units.ext hh
    have h' : inv (↑t⁻¹:R) = (t:R) := by
      have e : Units.map inv.toMonoidHom t⁻¹ = t := by rw [map_inv,hi,inv_inv]
      exact congrArg Units.val e
    simpa [mer,hg] using (inv.symm_apply_eq.mpr h'.symm)

/-- Lemma 4.2 for the group stabilization. No condition on the boundary
isomorphism other than commutativity with the marked maps is used. -/
theorem stable_transfer (K : Meridian b) (M : Meridian m) (N : Meridian n)
    (hβ : Represents b t β) (hρ : Represents m t ρ) (hη : Represents n t η)
    (hi : ρ.comp i = (linear I).comp β) (hj : η.comp j = (linear J).comp γ) (hb : i b = m)
    (inv : R ≃+* R) (hinv : inv (t:R) = (↑t⁻¹:R)) (hs : StableIso i j m n)
    {k : ℕ} (h : Reaches I k) : Reaches J k := by
  obtain ⟨a,f,g,hf,hg⟩ := hs.retracts
  have he : ∀ x, g (f (i x)) = i x := fun x => by rw [hf,hg,a.symm_apply_apply]
  obtain ⟨σ,hs,hs'⟩ := signs M N f g (by rw [←hb,he]) inv hinv
  obtain ⟨L,hl,el⟩ := functor M N f hρ hη σ hs
  obtain ⟨Q,hq,eq⟩ := functor N M g hη hρ σ.symm hs'
  have back := boundary_inverse K M N hβ hi hb f g he σ L Q hl hq el eq
  have keep : ∀ v, L (I v) ∈ LinearMap.range J := by
    apply all_in K hβ hi (P:=fun a => L a ∈ LinearMap.range J)
    · intro x y hx hy; rw [map_add];exact Submodule.add_mem _ hx hy
    · rw [map_zero];exact Submodule.zero_mem _
    · intro s x hx; rw [hl];exact Submodule.smul_mem _ _ hx
    · intro x hx
      rw [el _ ((compatible K M hb x).trans hx),hf]
      exact in_range hj _
  obtain ⟨p,hp,v,hv,ht,x,hx⟩ := h
  obtain ⟨w,hw⟩ := keep v
  refine ⟨σ p,Irreducible.map σ hp,w,?_,?_,L x,?_⟩
  · intro h0
    apply hv
    rw [←back v,←hw,h0,map_zero]
  · rw [hw,←hl,ht,map_zero]
  · rw [hw,hx,hl,map_pow]

/-- Comparison with any epimorphism needs no module at all on the other side.
An endomorphism of G retracting onto the boundary image would split I. -/
theorem no_onto (K : Meridian b)
    (hβ : Represents b t β) (hρ : Represents m t ρ)
    (hi : ρ.comp i = (linear I).comp β) (hb : i b = m)
    {k l : ℕ} (Hlev : Levels I k l) (hk : l < k)
    (j : C →* H) (hj : Function.Surjective j) (n : H) : ¬ StableIso i j m n := by
  intro hs
  obtain ⟨a,f,g,hf,hg⟩ := hs.retracts
  let F := g.comp f
  have he : ∀ x, F (i x) = i x := fun x => by rw [MonoidHom.comp_apply,hf,hg,a.symm_apply_apply]
  have hm : F m = m := by rw [←hb,he]
  obtain ⟨L,hL,_⟩ := hρ.2 A (ρ.comp F) (by rw [MonoidHom.comp_apply,hm,hρ.1])
  have hl (x : G) : L (ρ x).v = (ρ (F x)).v :=
    congrArg (fun q : G →* Aff R A => (q x).v) hL
  have back : ∀ v, L (I v) = I v := by
    apply all_in K hβ hi (P:=fun a => L a = a)
    · intro x y hx hy; rw [map_add,hx,hy]
    · exact map_zero _
    · intro s x hx; rw [map_smul,hx]
    · intro x _;rw [hl,he]
  have keep : ∀ x, L x ∈ LinearMap.range I := by
    intro x
    have top : x ∈ Submodule.span R (Set.range fun z => (ρ z).v) := by rw [spans hρ];trivial
    induction top using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,rfl⟩ := hx
      obtain ⟨c,hc⟩ := hj (f z)
      change L (ρ z).v ∈ _
      rw [hl,show F z = i (a.symm c) by rw [MonoidHom.comp_apply,←hc,hg]]
      exact in_range hi _
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul];exact Submodule.smul_mem _ _ ha
  have ht : 0 < k := by omega
  obtain ⟨p,hp,v,hv,hy,x,hx⟩ := (Hlev.ambient k ht).mpr le_rfl
  obtain ⟨w,hw⟩ := keep x
  apply not_le_of_gt hk
  exact (Hlev.inside k ht).mp ⟨p,hp,v,hv,hy,w,by rw [hw,←map_smul,←hx,back]⟩
end BK.Aff
