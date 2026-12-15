import BoundaryKernels.Criterion

/-!
A second, shorter proof. Read the handles on the CAPPED forward half.
Only surjectivity from the middle is needed on the uncapped half. There
is no hypothesis about descent of representations through either gluing.
-/
noncomputable section
namespace BK.Geo
open Square

section
variable {B G H D : Type} [Group B] [Group G] [Group H] [Group D]

/-- Use the shift model directly on the capped trace. -/
theorem capped_injective {m n : G} {j : G →* H} (t : Trace j m n) (c : Colour m n) :
    Function.Injective j := by
  have zer : ∀ z, c.wind (letters m n z) = 1 := by
    intro z
    cases z <;> simp only [letters, pair, map_mul, map_inv, c.first, c.second,
      mul_inv_cancel, mul_one]
  obtain ⟨x,hx⟩ := Delay.model_solution linear _ _ c.wind c.first zer
  rw [map_letters] at hx
  obtain ⟨g,hg⟩ := t.extend _ (Delay.into c.wind) x hx
  intro a b e
  apply Delay.into_injective c.wind
  rw [← hg]
  exact congrArg g e

/-- Here the surjectivity of the old arrow replaces the separate extension
argument from the uncapped trace. -/
theorem capped_obstruction {m n : G} {j : G →* H} (t : Trace j m n) (c : Colour m n)
    {i : B →* G} (hi : Function.Surjective i) (k : B →* D)
    (s : H →* D) (hs : Function.Injective s) (eq : ∀ b, k b = s (j (i b))) :
    k.ker = i.ker ∧ Blocked k S3 ∧ ¬ Blocked i S3 := by
  have hj := capped_injective t c
  have hk : k.ker = i.ker := by
    ext b
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,eq,← map_one s,hs.eq_iff,← map_one j,hj.eq_iff]
  refine ⟨hk,⟨c.paint.comp i,?_,?_⟩,onto_unblocked i hi⟩
  · rw [hk]
    intro a ha
    change i a = 1 at ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,ha,map_one]
  · rintro ⟨q,hq⟩
    have h : (q.comp s).comp j = c.paint := by
      apply (MonoidHom.cancel_right hi).mp
      rw [← hq]
      exact MonoidHom.ext fun b => congrArg q (eq b).symm
    obtain ⟨x,hx⟩ := t.equation
    have hrel := congrArg (q.comp s) hx
    rw [relation_map,map_one,← MonoidHom.comp_apply,← MonoidHom.comp_apply (q.comp s),
      h,c.blue,c.red] at hrel
    exact no3 _ hrel

end

namespace Movie
variable {B Y R L P : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace R]
  [TopologicalSpace L] [TopologicalSpace P] (i : C(B,Y)) (k : C(B,R)) (b : C(L,R))

/-- No calculation of the boundary group, the group of R or the group of
the double is required. The marked map from the starting exterior to the cap
is represented by the actual inclusion of the right summand. -/
theorem direct (x : B) (y : L) (δ : Path (k x) (b y))
    (hb : Function.Surjective (induced b y)) (hi : Function.Surjective (induced i x))
    {m n : Pi1 (i x)} (c : Colour m n)
    (t : Trace (induced (Glue.right k i) (i x)) m n) :
    (induced (finish i k b) x).ker = (induced i x).ker ∧
    Blocked (induced (finish i k b) x) S3 ∧ ¬ Blocked (induced i x) S3 := by
  obtain ⟨e,he⟩ := Reflect.comparison (first i k) b y hb δ
  obtain ⟨d,hd⟩ := square k i (first i k) (Glue.right k i) (Glue.seam_eq k i) x
  let u := induced (Reflect.front (first i k) b) (first i k (k x))
  let s := (e.symm.toMonoidHom.comp u).comp (along d).toMonoidHom
  have hs : Function.Injective s :=
    (e.symm.injective.comp (Reflect.front_inj _ _ _)).comp (along d).injective
  apply capped_obstruction t c hi _ s hs
  intro w
  erw [induced_comp k (Reflect.back (first i k) b) x w]
  change _ = e.symm (u (along d (induced (Glue.right k i) (i x) (induced i x w))))
  rw [hd]
  exact (e.eq_symm_apply).mpr (he _)

/-- The sole compatibility requirement for the forward handles is that their
composite IS the marked inclusion into the capped forward space. -/
theorem from_handles [PathConnectedSpace B] (u : C(Y,P)) (v : C(P, Cap i k))
    (h : v.comp u = Glue.right k i)
    (x : B) (y : L) (δ : Path (k x) (b y))
    (hb : Function.Surjective (induced b y)) (hi : Function.Surjective (induced i x))
    {m n : Pi1 (i x)} (c : Colour m n) {z : Pi1 (u (i x))}
    (hu : Birth (induced u (i x)) z)
    (hv : Saddle (induced v (u (i x))) (relation (induced u (i x) m) (induced u (i x) n) z)) :
    Short.Verdict i (finish i k b) x := by
  have t : Trace (induced (v.comp u) (i x)) m n := by
    rw [show induced (v.comp u) (i x) =
      (induced v (u (i x))).comp (induced u (i x)) from MonoidHom.ext (induced_comp u v _)]
    exact handles hu hv
  rw [h] at t
  obtain ⟨hk,hf,h0⟩ := direct i k b x y δ hb hi c t
  exact ⟨hk,hf,h0,fun _ _ s _ _ mi mk => Pair.exclude s _ hf h0 mi mk⟩

end Movie
end BK.Geo


namespace BK.Geo.Short
open Strip Cylinder Movie
open scoped unitInterval
variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P] (S : Set X) (x : X)
  (u : C(X × I,P)) {Ω : Set Plane} {a d : Ω} {o : Ω × I}

/-- Main geometric reduction. Start with the product exterior and read both
handles on its capped extension. The quantified data AFTER the strip may
depend on its actual embedding. There is no gluing hypothesis on π₁. -/
theorem capped_test [PathConnectedSpace (wall S)] (hΩ : IsOpen Ω)
    (A : Path o (a,(0 : I))) (B : Path o (d,(1 : I)))
    (dx : Pi1 (a,(0 : I))) (dm : Pi1 (d,(1 : I))) (n' : Pi1 o)
    (chart : C(Ω × I,P)) (hc : Topology.IsEmbedding chart) (ho : Path (u (base x)) (chart o))
    {m n : Pi1 x} (c : Colour m n) {z : Pi1 (u (base x))}
    (hu : Birth (induced u (base x)) z)
    (hx : along (route ho) (induced chart o (along (route A) dx)) = z)
    (hm : along (route ho) (induced chart o (along (route B) dm)) =
      induced u (base x) (induced (floorMap X) x m))
    (hn : along (route ho) (induced chart o n') =
      induced u (base x) (induced (floorMap X) x n)) :
    ∃ p : Path (a,(0 : I)) (d,(1 : I)), HasStrip p ∧ Function.Injective (chart ∘ p) ∧
      loop ((A.trans p).trans B.symm) =
        word (along (route B) dm) n' (along (route A) dx) ∧
      ∀ (R L : Type) [TopologicalSpace R] [TopologicalSpace L] (k : C(wall S,R))
        (v : C(P,Cap (incl S) k)) (b : C(L,R)) (y : L),
        v.comp u = Glue.right k (incl S) → Path (k (bottom S x)) (b y) →
        Function.Surjective (induced b y) →
        Saddle (induced v (u (base x)))
          (along (route ho) (induced chart o (seamLoop A dx dm p))) →
        Verdict (incl S) (finish (incl S) k b) (bottom S x) := by
  obtain ⟨p,hp,hw,he⟩ := prepare A B dx dm n' hΩ
  refine ⟨p,hp,hc.injective.comp (embedded hp),hw,?_⟩
  intro R L _ _ k v b y h δ hb hv
  let f := (along (route ho)).toMonoidHom.comp (induced chart o)
  have eq : f (seamLoop A dx dm p) = relation (induced u (base x) (induced (floorMap X) x m))
      (induced u (base x) (induced (floorMap X) x n)) z := by
    rw [he,relation_map]
    exact congrArg₂ (fun a' b' => relation a' b' (f (along (route A) dx))) hm hn |>.trans
      (congrArg (relation _ _) hx)
  change Saddle _ (f (seamLoop A dx dm p)) at hv
  rw [eq] at hv
  have hcol : Colour (induced (floorMap X) x m) (induced (floorMap X) x n) :=
    c.pull (collapse x).toMonoidHom _ _ ((collapse x).apply_symm_apply m)
      ((collapse x).apply_symm_apply n)
  exact from_handles (incl S) k b u v h (bottom S x) y δ hb (onto S x) hcol hu hv

end BK.Geo.Short

