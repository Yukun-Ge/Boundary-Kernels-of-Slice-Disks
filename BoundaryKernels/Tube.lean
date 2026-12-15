import BoundaryKernels.Rim

/-!
A punctured tube as a closed half-infinite collar. For the usual punctured
radial coordinate 0 < r ≤ 1 the end parameter can be taken as 1/r - 1.
The proof only needs a product structure on the end. Its cross section
can be any space, including the total space of a normal circle bundle.
-/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Grid
variable {X B Z W : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace Z] [TopologicalSpace W]

abbrev Ray := Set.Ici (0 : ℝ)

/-- K and T are closed in the complement, not necessarily in its ambient manifold. -/
structure Tube (B X Z : Type) [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Z] where
  K : Set X
  T : Set X
  kc : IsClosed K
  tc : IsClosed T
  covers : ∀ x, x ∈ K ∨ x ∈ T
  inside : B ≃ₜ K
  coord : T ≃ₜ Z × ↥Ray
  edge : ∀ p : T, p.val ∈ K ↔ (coord p).2.val = 0

namespace Tube
variable (s : Tube B X Z)

def slide (t : I) (v : ↥Ray) : ↥Ray :=
  ⟨(t : ℝ) * v.val,mul_nonneg t.2.1 v.property⟩

theorem sliding : Continuous (fun p : I × ↥Ray => slide p.1 p.2) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _

def move (t : I) (p : s.T) : s.T :=
  s.coord.symm ((s.coord p).1,slide t (s.coord p).2)

theorem continuous_move : Continuous (fun p : I × s.T => s.move p.1 p.2) :=
  s.coord.symm.continuous.comp (((s.coord.continuous.comp continuous_snd).fst).prodMk
    (sliding.comp (continuous_fst.prodMk (s.coord.continuous.comp continuous_snd).snd)))

theorem at_zero (p : s.T) : (s.move 0 p).val ∈ s.K := by
  rw [s.edge,move,s.coord.apply_symm_apply]
  exact zero_mul _

theorem at_one (p : s.T) : s.move 1 p = p := by
  apply s.coord.injective
  rw [move,s.coord.apply_symm_apply]
  exact Prod.ext rfl (Subtype.ext (one_mul _))

theorem on_edge (t : I) (p : s.T) (h : p.val ∈ s.K) : s.move t p = p := by
  apply s.coord.injective
  rw [move,s.coord.apply_symm_apply]
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (t : ℝ) * _ = _
  rw [(s.edge p).mp h,mul_zero]

open Classical in
def deform (p : I × X) : X :=
  if h : p.2 ∈ s.T then (s.move p.1 ⟨p.2,h⟩).val else p.2

theorem on_tube (p : I × X) (h : p.2 ∈ s.T) :
    s.deform p = (s.move p.1 ⟨p.2,h⟩).val := by
  rw [deform,dif_pos h]

theorem fixed (p : I × X) (h : p.2 ∈ s.K) : s.deform p = p.2 := by
  by_cases ht : p.2 ∈ s.T
  · rw [s.on_tube p ht,s.on_edge _ _ h]
  · rw [deform,dif_neg ht]

theorem glue : Continuous s.deform := by
  let a : Set (I × X) := Prod.snd ⁻¹' s.K
  let b : Set (I × X) := Prod.snd ⁻¹' s.T
  have cover : a ∪ b = Set.univ := Set.eq_univ_of_forall fun p => s.covers p.2
  rw [continuous_iff_continuousOn_univ,← cover]
  apply ContinuousOn.union_isClosed (s.kc.preimage continuous_snd) (s.tc.preimage continuous_snd)
  · exact continuous_snd.continuousOn.congr (fun p hp => s.fixed p hp)
  · rw [continuousOn_iff_continuous_restrict]
    let g : b → I × s.T := fun p => (p.val.1,⟨p.val.2,p.property⟩)
    have hg : Continuous g := continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    have he : b.restrict s.deform = fun p => (s.move (g p).1 (g p).2).val :=
      funext fun p => s.on_tube p.val p.property
    rw [he]
    exact continuous_subtype_val.comp (s.continuous_move.comp hg)

theorem into_core (x : X) : s.deform (0,x) ∈ s.K := by
  rcases s.covers x with a | b
  · rw [s.fixed _ a]
    exact a
  · rw [s.on_tube _ b]
    exact s.at_zero _

theorem finish (x : X) : s.deform (1,x) = x := by
  rcases s.covers x with a | b
  · exact s.fixed _ a
  · rw [s.on_tube _ b,s.at_one]

def embed : C(B,X) := (inc s.K).comp (s.inside : C(B,s.K))

def ret : C(X,B) :=
  ⟨fun x => s.inside.symm ⟨s.deform (0,x),s.into_core x⟩,s.inside.symm.continuous.comp
    ((s.glue.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩

theorem recover (x : B) : s.ret (s.embed x) = x := by
  apply s.inside.injective
  change s.inside (s.inside.symm _) = _
  rw [s.inside.apply_symm_apply]
  exact Subtype.ext (s.fixed _ (s.inside x).property)

theorem retract : s.ret.comp s.embed = ContinuousMap.id B :=
  ContinuousMap.ext s.recover

theorem first (x : X) : s.deform (0,x) = s.embed (s.ret x) := by
  change _ = (s.inside (s.inside.symm _)).val
  rw [s.inside.apply_symm_apply]

def collar {J : Set W} (p : Tube B (↥J) Z) : Collar B J where
  core := p.embed
  ret := p.ret
  retract := p.recover
  hom := ⟨p.deform,p.glue⟩
  start := p.first
  finish := p.finish
  fixed t x := p.fixed (t,p.embed x) (p.inside x).property

theorem over {J S D : Set W} {A : Type} [TopologicalSpace A] (h : J = S ∩ Dᶜ)
    (p : Tube B (↥J) Z) (q : Tube X (Pair.Outside D) A) (i : C(B,X))
    (eq : q.embed.comp i = (Rim.arrow h).comp p.embed) :
    Over i ((Rim.arrow h).comp p.collar.core) :=
  Rim.compare h p.collar i q.embed q.ret eq q.retract

end Tube
end BK.Geo.Grid

namespace BK.Geo.Grid
variable {B X Y T Z W A F G : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace A]
  [TopologicalSpace F] [TopologicalSpace G] {J S D₀ D₁ : Set W}

/-- A common tube chart along the boundary and two separate tube charts in
the complements suffice. Only the inclusions of the cores have to commute. -/
theorem Result.on_complements [PathConnectedSpace B] {i : C(B,X)} {k : C(B,Y)} {x : B}
    (v : Result i k x) {l : C(B,T)} {r : C(B,Z)} (a : Replace i l) (b : Replace k r)
    (h₀ : J = S ∩ D₀ᶜ) (h₁ : J = S ∩ D₁ᶜ)
    (e : Tube B (↥J) A) (u : Tube T (Pair.Outside D₀) F) (w : Tube Z (Pair.Outside D₁) G)
    (p : u.embed.comp l = (Rim.arrow h₀).comp e.embed)
    (q : w.embed.comp r = (Rim.arrow h₁).comp e.embed) :
    HasKernel (induced (Rim.arrow h₀) (e.embed x)) ∧
    (induced (Rim.arrow h₁) (e.embed x)).ker = (induced (Rim.arrow h₀) (e.embed x)).ker ∧
    ¬ ∃ f : W ≃ₜ W, Pair.Carries S D₁ D₀ f :=
  v.on_rim a b h₀ h₁ e.collar (Tube.over h₀ e u l p) (Tube.over h₁ e w r q)
end BK.Geo.Grid
