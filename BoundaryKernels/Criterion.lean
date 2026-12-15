import BoundaryKernels.Ambient
import BoundaryKernels.Strip

/-!
A single conditional test for the short example. The universal quantifiers
AFTER the strip witness allow the forward trace to depend on this strip.
-/
noncomputable section
namespace BK.Geo
open Square
open scoped unitInterval

namespace Strip
variable {Ω : Set Plane} {a b : Ω} {o : Ω × I}
  (A : Path o (a,(0 : I))) (B : Path o (b,(1 : I)))
  (dx : Pi1 (a,(0 : I))) (dm : Pi1 (b,(1 : I))) (n : Pi1 o)

/-- The geometric comparison loop, prior to applying the attaching map. -/
def seamLoop (p : Path (a,(0 : I)) (b,(1 : I))) : Pi1 o :=
  along (route A) dx * (along (route (A.trans p)) dm)⁻¹

theorem embedded {p : Path (a,(0 : I)) (b,(1 : I))} (h : HasStrip p) :
    Function.Injective p := by
  obtain ⟨c,_,_,_,_,hl,_,he,_⟩ := h
  intro t s e
  have q := congrArg coords e
  rw [he,he] at q
  exact Subtype.ext (congrArg Prod.fst (hl.injective q))

theorem prepare (hΩ : IsOpen Ω) :
    ∃ p : Path (a,(0 : I)) (b,(1 : I)), HasStrip p ∧
      loop ((A.trans p).trans B.symm) =
        word (along (route B) dm) n (along (route A) dx) ∧
      seamLoop A dx dm p = relation (along (route B) dm) n (along (route A) dx) := by
  obtain ⟨p,hp,hw⟩ := prescribed_strip hΩ A B
    (word (along (route B) dm) n (along (route A) dx))
  exact ⟨p,hp,hw,(parallel A B p dx dm n hw).symm⟩

end Strip

namespace Short
open Strip Cylinder Movie

/-- Equality takes place in the same group. The ambient statement quantifies
over independently chosen models of the two arrows, including changes of plugs. -/
def Verdict {B Y Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(B,Y)) (k : C(B,Z)) (x : B) : Prop :=
  (induced k x).ker = (induced i x).ker ∧
  Blocked (induced k x) S3 ∧ ¬ Blocked (induced i x) S3 ∧
  ∀ (W : Type) [TopologicalSpace W] (S D₁ D₀ : Set W),
    Pair.Models S D₁ k → Pair.Models S D₀ i → ¬ ∃ f : W ≃ₜ W, Pair.Carries S D₁ D₀ f

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P] (S : Set X) (x : X)
  (u : C(wall S,P)) {Ω : Set Plane} {a d : Ω} {o : Ω × I}

/-- The chart is a geometric input on the split level. Its two endpoint
meridians and the second old meridian must have the specified images.
For the saddle input use the actual transported loop in that chart. -/
theorem test [PathConnectedSpace (wall S)] (hΩ : IsOpen Ω)
    (A : Path o (a,(0 : I))) (B : Path o (d,(1 : I)))
    (dx : Pi1 (a,(0 : I))) (dm : Pi1 (d,(1 : I))) (n' : Pi1 o)
    (chart : C(Ω × I,P)) (hc : Topology.IsEmbedding chart) (ho : Path (u (bottom S x)) (chart o))
    {m n : Pi1 x} (c : Colour m n) {z : Pi1 (u (bottom S x))}
    (hu : Birth (induced u (bottom S x)) z)
    (hx : along (route ho) (induced chart o (along (route A) dx)) = z)
    (hm : along (route ho) (induced chart o (along (route B) dm)) =
      induced u (bottom S x) (liftLoop S x m))
    (hn : along (route ho) (induced chart o n') = induced u (bottom S x) (liftLoop S x n)) :
    ∃ p : Path (a,(0 : I)) (d,(1 : I)), HasStrip p ∧ Function.Injective (chart ∘ p) ∧
      loop ((A.trans p).trans B.symm) =
        word (along (route B) dm) n' (along (route A) dx) ∧
      ∀ (R L : Type) [TopologicalSpace R] [TopologicalSpace L]
        (v : C(P,R)) (b : C(L,R)) (y : L), Path (v (u (bottom S x))) (b y) →
        Function.Surjective (induced b y) →
        Saddle (induced v (u (bottom S x)))
          (along (route ho) (induced chart o (seamLoop A dx dm p))) →
        CanGlue (induced (v.comp u) (bottom S x)) (induced (incl S) (bottom S x))
          (capMap (incl S) (v.comp u) (bottom S x)) →
        Verdict (incl S) (finish (incl S) (v.comp u) b) (bottom S x) := by
  obtain ⟨p,hp,hw,he⟩ := prepare A B dx dm n' hΩ
  refine ⟨p,hp,hc.injective.comp (embedded hp),hw,?_⟩
  intro R L _ _ v b y δ hb hv gl
  let f := (along (route ho)).toMonoidHom.comp (induced chart o)
  have eq : f (seamLoop A dx dm p) =
      relation (induced u (bottom S x) (liftLoop S x m))
        (induced u (bottom S x) (liftLoop S x n)) z := by
    rw [he,relation_map]
    exact congrArg₂ (fun a' b' => relation a' b' (f (along (route A) dx))) hm hn |>.trans
      (congrArg (relation _ _) hx)
  change Saddle _ (f (seamLoop A dx dm p)) at hv
  rw [eq] at hv
  obtain ⟨hk,hf,hi⟩ := product_double S x u v b y δ hb c hu hv gl
  exact ⟨hk,hf,hi,fun _ _ s _ _ mi mk => Pair.exclude s _ hf hi mi mk⟩

end Short
end BK.Geo

