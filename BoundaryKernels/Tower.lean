import BoundaryKernels.Clear

/-! Theorem 1.1 in the category of marked group maps. The inputs from the
topology of a slice disk are explicit: an Alexander annihilator with unit
augmentation, nonzero image, and finiteness and torsion in the interior. -/
namespace BK
theorem StableIso.flip {G H B C : Type} [Group G] [Group H] [Group B] [Group C]
    {m : G} {n : H} {i : B →* G} {j : C →* H} (h : StableIso i j m n) :
    StableIso j i n m := by
  obtain ⟨S,T,gS,gT,s,t,a,u,hu⟩ := h
  refine ⟨T,S,gT,gS,t,s,a.symm,u.symm,?_⟩
  intro c
  rw [MulEquiv.symm_apply_eq,hu,a.apply_symm_apply]

noncomputable section
namespace Rational
open Prescribe Aff Height Polynomial
attribute [local instance] pid
variable {G B V A : Type} [Group G] [Group B] [AddCommGroup V] [Module L V]
  [AddCommGroup A] [Module L A] {m : G} {b : B}
  {β : B →* Aff L V} {ρ : G →* Aff L A} {i : B →* G} {I : V →ₗ[L] A}

abbrev arrow (i : B →* G) (m : G) (a : B) (f : ℤ[X]) := (glue m (i a) f).comp i

def Excludes (i : B →* G) (m : G) : Prop :=
  ∀ (C H : Type) [Group C] [Group H] (j : C →* H), Function.Surjective j →
    ∀ n, ¬ StableIso i j m n

theorem exclude (K : Meridian b) (hβ : Represents b t β) (hb : i b = m)
    {a : B} {p f : ℤ[X]} {l k : ℕ} (hf : Stage i m (i a) t β ρ I p l k f) :
    Excludes (arrow i m a f) (glue m (i a) f m) := by
  obtain ⟨_,_,_,_,_,H,hk,η,hη,_,e⟩ := hf
  exact fun _ _ _ _ j hj n => no_onto K hβ hη e (congrArg (glue m (i a) f) hb)
    H (Nat.lt_of_sub_pos hk) j hj n

theorem less (K : Meridian b) (M : Meridian m) (hβ : Represents b t β) (hb : i b = m)
    {a : B} {p f g : ℤ[X]} {l k k' : ℕ}
    (hf : Stage i m (i a) t β ρ I p l k f) (hg : Stage i m (i a) t β ρ I p l k' g)
    (hlt : k' < k) : ¬ StableIso (arrow i m a f) (arrow i m a g)
      (glue m (i a) f m) (glue m (i a) g m) := by
  intro hs
  obtain ⟨_,_,_,_,_,H,_,η,hη,_,e⟩ := hf
  obtain ⟨_,_,_,_,_,H',_,η',hη',_,e'⟩ := hg
  obtain ⟨F⟩ := Forward.meridian M (i a) f.coeff f.natDegree (f.coeff f.natDegree)
  obtain ⟨F'⟩ := Forward.meridian M (i a) g.coeff g.natDegree (g.coeff g.natDegree)
  have hk : 0 < k := by omega
  exact (not_le_of_gt hlt) ((H'.ambient k hk).mp (stable_transfer K F F' hβ hη hη' e e'
    (congrArg (glue m (i a) f) hb) reverse reverses hs ((H.ambient k hk).mpr le_rfl)))

/-- No chosen prime, lifted class, height, attachment, or separation test is an input. -/
theorem theorem_1_1 [Module.Finite L A] (K : Meridian b) (M : Meridian m)
    (hβ : Represents b t β) (hρ : Represents m t ρ) (hb : i b = m)
    (hi : ρ.comp i = (linear I).comp β) (ht : Module.IsTorsion L A)
    (hne : I ≠ 0) (D : ℤ[X]) (h1 : IsUnit (D.eval 1))
    (hD : ∀ v, specialize t D • I v = 0) :
    ∃ (a : B) (p : ℤ[X]) (h l : ℕ) (F : ℕ → ℤ[X]),
      a ∈ commutator B ∧ p.eval 1 = 1 ∧ Irreducible (specialize t p) ∧
      Levels I h l ∧ l ≤ h ∧
      (∀ k, h < k → Stage i m (i a) t β ρ I p l k (F k) ∧
        (arrow i m a (F k)).ker = i.ker ∧ Excludes (arrow i m a (F k)) (glue m (i a) (F k) m)) ∧
      ∀ k k', h < k → h < k' → k ≠ k' →
        ¬ StableIso (arrow i m a (F k)) (arrow i m a (F k'))
          (glue m (i a) (F k) m) (glue m (i a) (F k') m) := by
  obtain ⟨a,p,ha,hz,hp,hdeg,hir,hy⟩ := choose K hβ hi hne D h1 hD
  obtain ⟨h,l,hl,hle,T⟩ := tower M hρ ht i I hi a ha hz p hp hdeg hir hy
  have all : ∀ k, ∃ f, h < k → Stage i m (i a) t β ρ I p l k f := by
    intro k
    by_cases hk : h < k
    · obtain ⟨f,hf⟩ := T k hk
      exact ⟨f,fun _ => hf⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose F hF using all
  refine ⟨a,p,h,l,F,ha,hp,hir,hl,hle,?_,?_⟩
  · intro k hk
    have hf := hF k hk
    exact ⟨hf,hf.2.2.2.1,exclude K hβ hb hf⟩
  · intro k k' hk hk' ne he
    rcases lt_or_gt_of_ne ne with h|h
    · exact less K M hβ hb (hF k' hk') (hF k hk) h he.flip
    · exact less K M hβ hb (hF k hk) (hF k' hk') h he
end Rational
end
end BK
