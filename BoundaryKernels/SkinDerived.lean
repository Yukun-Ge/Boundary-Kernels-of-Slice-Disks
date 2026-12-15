import BoundaryKernels.SkinTower

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Derived Split Prescribe
attribute [local instance] derivedSeries_normal
variable {B G H T : Type} [Group B] [Group G] [Group H] [Group T]
  {O : Set E}
lemma dq_iso (n : ℕ) (e : G ≃* H) :
    Bijective (induce n e.toMonoidHom) := by
  have v : LeftInverse (induce n e.symm.toMonoidHom) (induce n e.toMonoidHom) := by
    intro y
    obtain ⟨x,rfl⟩ := onto n G y
    exact congrArg (π n G) (e.symm_apply_apply x)
  refine ⟨v.injective,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := onto n H y
  exact ⟨π n G (e.symm x),congrArg (π n H) (e.apply_symm_apply x)⟩
lemma dq_comp (n : ℕ) (f : G →* H) (g : H →* T) :
    induce n (g.comp f) = (induce n g).comp (induce n f) := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨x,rfl⟩ := onto n G a
  rfl
lemma alex_comp (f : G →* H) (g : H →* T) (a : Alexander G) :
    Amap (g.comp f) a = Amap g (Amap f a) :=
  Subtype.ext (DFunLike.congr_fun (dq_comp 2 f g) a.val)

lemma change_both (f : G →* H) (e : B ≃* G) (v : H ≃* T) (n : ℕ)
    (p : Bijective (induce n f)) :
    Bijective (induce n (v.toMonoidHom.comp (f.comp e.toMonoidHom))) := by
  rw [dq_comp,dq_comp]
  exact (dq_iso n v).comp (p.comp (dq_iso n e))

lemma precompose (e : G ≃* H) : Bijective (fun q : H →* T => q.comp e.toMonoidHom) := by
  constructor
  · intro f g h
    refine MonoidHom.ext fun a => ?_
    obtain ⟨x,rfl⟩ := e.surjective a
    exact DFunLike.congr_fun h x
  intro f
  exact ⟨f.comp e.symm.toMonoidHom,MonoidHom.ext fun x => congrArg f (e.symm_apply_apply x)⟩

lemma boundary_same (X Z : Seed O) (m : Round.Design O) (a : Seed.Construction X Z m)
    (x : O) : Same (induced (Round.actual m X.c) x) (Z.raw x) := by
  let e : ↥(Round.body m X.c) ≃ₜ Z.c.openPart :=
    Homeomorph.setCongr (by change _ = Round.outsideSet Z.c.core;rw [a.2.1])
  let i := Round.actual m X.c
  let f : C(↥(Round.body m X.c),↥Z.c.openPart) := e
  have h : f.comp i = Z.c.initial := rfl
  obtain ⟨d,g⟩ := Geo.square i (ContinuousMap.id O) f Z.c.initial h x
  let p := (MulEquiv.ofBijective _ (homeo_bij e (i x))).trans (along d).symm
  refine ⟨p,fun u => ?_⟩
  have k := g u
  rw [induced_id] at k
  exact (along d).symm_apply_eq.mpr k.symm

def Preserves (X Z : Seed O) (x : O) (k r : ℕ) : Prop :=
  ∃ j : Pi1 (X.edgeMap (foot O x)) →* Pi1 (Z.edgeMap (foot O x)),
    Injective j ∧ j.comp (X.arrow x) = Z.arrow x ∧ Bijective (induce k j) ∧
    (Stationary (Pi1 (X.c.initial x)) → ∀ n : ℕ, 1 ≤ n → Bijective (induce n j)) ∧
    Bijective (Amap j) ∧ (∀ a, Amap j (Amap (X.arrow x) a) = Amap (Z.arrow x) a) ∧
    (∀ u a, Amap j (deck u a) = deck (j u) (Amap j a)) ∧
    (∀ (F : Type) [Group F] [Finite F], Nat.card F < r →
      Bijective (fun f : Pi1 (Z.edgeMap (foot O x)) →* F => f.comp j))

variable (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
    (b : Split.Ends.Room O d) (A : Path (Split.o h j) (Split.far j))
    [PathConnectedSpace O] (X Z : Seed O)
attribute [local instance] Seed.conn
local notation "ξ" => anchorOld h j
local notation "ι" => boundaryGroup h j X.c.initial
local notation "μ" => peripheral h j b A

theorem preserve {k r : ℕ} {m : Round.Design O} {w}
    (c : RoundedChoice h j b A X.c w m) (a : Seed.Construction X Z m)
    (u : Member ι (ι μ) k r w) : Preserves X Z ξ k r := by
  obtain ⟨p,g⟩ := c.2
  obtain ⟨q,t⟩ := boundary_same X Z m a ξ
  let f := attach w (ι μ)
  let e := (X.bulk ξ).symm
  let v := (p.trans q).trans (Z.bulk ξ)
  let l := v.toMonoidHom.comp (f.comp e.toMonoidHom)
  have lq : l.comp (X.arrow ξ) = Z.arrow ξ := by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨z,rfl⟩ := (common X ξ).2 y
    change Z.bulk ξ (q (p (f ((X.bulk ξ).symm (X.arrow ξ _))))) = _
    rw [←Seed.triangle,MulEquiv.symm_apply_apply]
    have ee : q (p (f (X.raw ξ z))) = Z.raw ξ z := (congrArg q (g z)).trans (t z)
    rw [ee,Z.triangle]
  have la : Bijective (Amap l) := by
    have h₁ := Amap_bijective _ (dq_iso 2 e)
    have h₂ := Amap_bijective _ (dq_iso 2 v)
    have g : ⇑(Amap l) = (Amap v.toMonoidHom) ∘ ((Amap f) ∘ (Amap e.toMonoidHom)) := by
      funext z;unfold l;rw [alex_comp,alex_comp];rfl
    rw [g]
    exact h₂.comp (u.integral.comp h₁)
  refine ⟨l,v.injective.comp (u.injective.comp e.injective),lq,
    change_both f e v k u.derived,fun st n hn => change_both f e v n (u.all_derived st n hn),
    la,fun a => ?_,Amap_deck l,?_⟩
  · rw [←alex_comp,lq]
  intro F _ _ w
  exact (precompose (T:=F) e).comp ((u.small F w).comp (precompose (T:=F) v))
set_option maxHeartbeats 3400000
/-- A single statement on actual disk complement groups. -/
theorem disk_family [Group.FG (Pi1 (X.c.initial ξ))]
    (hi : Surjective ι) (M : Meridian (ι μ)) (k : ℕ) (hk : 2 ≤ k)
    (unb : Filling.Unbounded (Pi1 (X.c.initial ξ))) (bound : ℕ) :
    ∃ (r : ℕ → ℕ) (m : ℕ → Round.Design O) (Z : ℕ → Seed O),
      StrictMono r ∧ (∀ n, bound < r n) ∧
      (∀ n, Seed.Construction X (Z n) (m n) ∧ ((Z n).arrow ξ).ker = (X.arrow ξ).ker ∧
        Preserves X (Z n) ξ k (r n) ∧ LeastOrder ((Z n).arrow ξ) (r n)) ∧
      (∀ n l, n ≠ l → ¬ (Z n).carries (Z l)) ∧
      (∀ n l, n ≠ l → ∀ x y, ¬ StableIso ((Z n).arrow ξ) ((Z l).arrow ξ) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Surjective f →
        ∀ x y, ¬ StableIso ((Z n).arrow ξ) f x y) := by
  obtain ⟨r,w,m,P,t,l,H,u⟩ := family h j b A X hi M k hk unb bound
  refine ⟨r,m,P,t,l,fun n => ?_,u⟩
  obtain ⟨c,f,g,v,e⟩ := H n
  exact ⟨g,v,preserve h j b A X (P n) c g f,e⟩
end Ball

end BK.Geo.Skin
