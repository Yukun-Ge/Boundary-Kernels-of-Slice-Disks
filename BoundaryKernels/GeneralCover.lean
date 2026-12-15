import BoundaryKernels.ReverseIso

/-! A marked presentation for any relator represented by the attaching loop.
All four spaces are genuine topological spaces. Constructing the covers and the
annulus on a smooth disk movie is a separate realization problem. -/
noncomputable section
namespace BK.Geo.Grid
open Movie Reflect
variable {B Y R L P : Type} [TopologicalSpace B] [TopologicalSpace Y]
  [TopologicalSpace R] [TopologicalSpace L] [TopologicalSpace P]
  {i : C(B,Y)} {k : C(B,R)} {b : C(L,R)} {x : B}

structure Geometry (i : C(B,Y)) (k : C(B,R)) (b : C(L,R)) (x : B)
    (P : Type) [TopologicalSpace P] (r : Attach.Pre (Pi1 (i x))) where
  birth : Step Y P
  crossing : Crossing birth.U birth.V
  reach : Path (birth.collar.core (i x)) (lhs birth.U birth.V crossing.start)
  birth_disk : SimplyConnectedSpace birth.V
  saddle : Step P (Cap i k)
  saddle_disk : SimplyConnectedSpace saddle.V
  belt : Belt (↥(saddle.U ∩ saddle.V))
  annulus : saddle.Attached (birth.arrow (i x))
    (substitute (induced birth.arrow (i x)) (birth.fresh (i x) crossing reach) r) belt
  marked : saddle.arrow.comp birth.arrow = Glue.right k i
  middle : L
  toMiddle : Path (k x) (b middle)
  reverse : Reverse b
  join : Joint (first i k) b

theorem cap_iso {r : Attach.Pre (Pi1 (i x))} (H : Geometry i k b x P r) :
    ∃ e : presented r ≃* Pi1 (Glue.right k i (i x)),
      ∀ a, e (old r a) = induced (Glue.right k i) (i x) a := by
  have h := forward_iso H.birth H.saddle (i x) H.crossing H.reach
    H.birth_disk H.saddle_disk H.belt r H.annulus
  rw [H.marked] at h
  exact h

/-- The group conclusion of Lemma 2.1. The isomorphism remembers the entire
boundary arrow. Instantiate r with Attach.raw or Forward.raw. -/
theorem general_cover {r : Attach.Pre (Pi1 (i x))} (H : Geometry i k b x P r) :
    ∃ e : presented r ≃* Pi1 (finish i k b x),
      ∀ a, e (old r (induced i x a)) = induced (finish i k b) x a := by
  obtain ⟨q,hq⟩ := cap_iso H
  have hm := H.reverse.onto H.middle
  obtain ⟨e,he⟩ := Reflect.comparison (first i k) b H.middle hm H.toMiddle
  obtain ⟨d,hd⟩ := square k i (first i k) (Glue.right k i) (Glue.seam_eq k i) x
  let u := MulEquiv.ofBijective _ (H.join.bijective H.middle hm (first i k (k x)))
  refine ⟨(((q.trans (along d)).trans u).trans e.symm),?_⟩
  intro a
  change e.symm (u (along d (q (old r (induced i x a))))) = _
  rw [hq,hd]
  erw [induced_comp k (Reflect.back (first i k) b) x a]
  exact e.symm_apply_eq.mpr (he _).symm

theorem general_kernel {r : Attach.Pre (Pi1 (i x))} (H : Geometry i k b x P r)
    (hinj : Function.Injective (old r)) :
    (induced (finish i k b) x).ker = (induced i x).ker := by
  obtain ⟨e,he⟩ := general_cover H
  ext a
  rw [MonoidHom.mem_ker,←he,e.map_eq_one_iff,←map_one (old r),hinj.eq_iff]
  rfl

theorem extension_test {r : Attach.Pre (Pi1 (i x))} (H : Geometry i k b x P r)
    {F : Type} [Group F] (q : Pi1 x →* F) :
    Extends (induced (finish i k b) x) q ↔ Extends ((old r).comp (induced i x)) q := by
  obtain ⟨e,he⟩ := general_cover H
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.comp e.toMonoidHom,MonoidHom.ext fun a => congrArg f (he a)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.comp e.symm.toMonoidHom,MonoidHom.ext fun a =>
      congrArg f (e.symm_apply_eq.mpr (he a).symm)⟩
end BK.Geo.Grid
