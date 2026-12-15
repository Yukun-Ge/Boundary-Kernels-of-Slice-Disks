import BoundaryKernels.SkinAmbient

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Round Grid Split.Ends Prescribe Monoid.Coprod
attribute [local instance] Seed.conn
set_option maxHeartbeats 3500000
variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
    (b : Room O d) (A : Path (Split.o h j) (Split.far j))
    [PathConnectedSpace O] (X : Seed O)
local notation "ξ" => anchorOld h j
local notation "G₀" => Pi1 (X.c.initial (anchorOld h j))
local notation "ι" => boundaryGroup h j X.c.initial
local notation "μ" => peripheral h j b A
local notation "m₀" => (boundaryGroup h j X.c.initial) (peripheral h j b A)

lemma from_choice {w : Word (Co G₀)} {m : Design O}
    (k : RoundedChoice h j b A X.c w m) : Surface m X.c X.d := by
  obtain ⟨_,_,_,g⟩ := k.1
  exact from_word h j b A X.good g

variable [Group.FG (Pi1 (X.c.initial (anchorOld h j)))] (hi : Surjective (boundaryGroup h j X.c.initial))
  (M : Meridian (boundaryGroup h j X.c.initial (peripheral h j b A))) (k : ℕ) (hk : 2 ≤ k)
include hi M hk

theorem prescription {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (ha : Interp.Nonabelian S) {D : Set (G₀ →* S)} (sel : Selection D) :
    ∃ w m Z, Outcome ι m₀ D k w ∧ RoundedChoice h j b A X.c w m ∧
      Seed.Construction X Z m ∧ (Z.arrow ξ).ker = (X.arrow ξ).ker ∧
      (∀ q : G₀ →* S, Extends (Z.arrow ξ)
        ((q.comp (X.bulk ξ).symm.toMonoidHom).comp (X.arrow ξ)) ↔ q ∉ D) ∧
      defect (Z.arrow ξ) S = Nat.card ↥D ∧
      (D.Nonempty → LeastOrder (Z.arrow ξ) (Nat.card S)) := by
  obtain ⟨w,m,a,g,p,v,t,l⟩ := rounded_prescription h j b A X.c hi M k hk ha sel
  let s := from_choice h j b A X g
  let Z := X.produce h j m s
  refine ⟨w,m,Z,a,g,X.built h j m s,Z.kernels ξ X p,fun q => ?_,
    (Z.counts ξ S).trans t,fun e => Z.least ξ (l e)⟩
  rw [Z.extend]
  have e : ((q.comp (X.bulk ξ).symm.toMonoidHom).comp (X.arrow ξ)).comp (induced (foot O) ξ) =
      q.comp ι := by
    ext u
    change q ((X.bulk ξ).symm (X.arrow ξ _)) = q (X.raw ξ u)
    rw [←Seed.triangle,MulEquiv.symm_apply_apply]
  rw [e]
  exact v q

theorem family (unb : Filling.Unbounded G₀) (bound : ℕ) :
    ∃ (r : ℕ → ℕ) (w : ℕ → Word (Co G₀)) (m : ℕ → Design O) (Z : ℕ → Seed O),
      StrictMono r ∧ (∀ n, bound < r n) ∧
      (∀ n, RoundedChoice h j b A X.c (w n) (m n) ∧ Member ι m₀ k (r n) (w n) ∧
        Seed.Construction X (Z n) (m n) ∧ ((Z n).arrow ξ).ker = (X.arrow ξ).ker ∧
        LeastOrder ((Z n).arrow ξ) (r n)) ∧
      (∀ n l, n ≠ l → ¬ (Z n).carries (Z l)) ∧
      (∀ n l, n ≠ l → ∀ x y, ¬ StableIso ((Z n).arrow ξ) ((Z l).arrow ξ) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Surjective f →
        ∀ x y, ¬ StableIso ((Z n).arrow ξ) f x y) := by
  obtain ⟨r,w,m,g,t,F,_⟩ := rounded_family h j b A X.c hi M k hk unb bound
  let s (n : ℕ) := from_choice h j b A X (F n).1
  let Z (n : ℕ) := X.produce h j (m n) (s n)
  have a (n : ℕ) := (Z n).least ξ (n:=r n) (F n).2.2.2
  refine ⟨r,w,m,Z,g,t,fun n => ⟨(F n).1,(F n).2.1,X.built h j _ (s n),
    (Z n).kernels ξ X (F n).2.2.1,a n⟩,?_,?_,?_⟩
  · exact fun n l e => (Z n).separate (Z l) ξ (a n) (a l) (fun u => e (g.injective u))
  · exact fun n l e => (a n).separates (a l) (fun u => e (g.injective u))
  exact fun n _ _ _ _ _ v => (a n).no_onto v
end Ball

end BK.Geo.Skin
