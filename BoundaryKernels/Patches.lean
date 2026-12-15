import BoundaryKernels.Labels

/-! Glue a rule on U to endpoint transport on V.
No connectedness of the overlap is used here. -/
noncomputable section
open scoped unitInterval
open Set
namespace BK.Geo.Grid
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group F]
  {U V : Set X}

def inc (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩

def into (f : C(Y,X)) (h : ∀ y, f y ∈ U) : C(Y,U) :=
  ⟨fun y => ⟨f y,h y⟩,f.continuous.subtype_mk _⟩

structure OpenPair (U V : Set X) : Prop where
  first : IsOpen U
  second : IsOpen V
  union : ∀ x, x ∈ U ∨ x ∈ V

namespace OpenPair
variable (D : OpenPair U V)

def atlas : Cover X where
  patch i := if i then V else U
  opened i := by cases i; exact D.first; exact D.second
  covers x := by
    rcases D.union x with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

/-- An unbundled path function whose restriction to each patch is a rule. -/
def assemble (v : C(I,X) → F)
    (ok : ∀ i, ∃ r : Rule (D.atlas.patch i) F,
      ∀ p : C(I,D.atlas.patch i), v ((inc _).comp p) = r.val p) :
    Weight D.atlas F where
  val := v
  point x := by
    obtain ⟨i,hi⟩ := D.atlas.covers x
    obtain ⟨r,hr⟩ := ok i
    exact (hr (ContinuousMap.const I ⟨x,hi⟩)).trans (r.point _)
  split p a b c hab hbc hs := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨r,hr⟩ := ok i
    let f := into (part p a c) (fun t => hi _ (between (hab.trans hbc) t))
    have hb : b ∈ Icc (line a c 0) (line a c 1) := by rw [at0,at1]; exact ⟨hab,hbc⟩
    obtain ⟨t,ht⟩ := intermediate_value_univ _ _ (line a c).continuous hb
    have h (s u : I) : v (part p (line a c s) (line a c u)) = r.val (part f s u) := by
      rw [← nested]
      exact hr (part f s u)
    have e := r.split f 0 t 1
    rw [← h,← h,← h,at0,at1,ht] at e
    exact e
  flat H hs := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨r,hr⟩ := ok i
    let K := into H hi
    have h (s : I) : v (row H s) = r.val (row K s) := hr (row K s)
    have k (t : I) : v (col H t) = r.val (col K t) := hr (col K t)
    rw [h,k,k,h]
    exact r.flat K

end OpenPair

namespace Join
variable (r : Rule U F) (g : X → F)

def Agree (V : Set X) : Prop :=
  ∀ p : C(I,U), (∀ t, (p t).val ∈ V) →
    r.val p = (g (p 0).val)⁻¹ * g (p 1).val

open Classical in
def read (p : C(I,X)) : F :=
  if h : ∀ t, p t ∈ U then r.val (into p h) else (g (p 0))⁻¹ * g (p 1)

theorem onU (p : C(I,U)) : read r g ((inc U).comp p) = r.val p := by
  unfold read
  erw [dif_pos (fun t => (p t).property)]
  rfl

theorem onV (a : Agree r g V) (p : C(I,V)) :
    read r g ((inc V).comp p) = (g (p 0).val)⁻¹ * g (p 1).val := by
  unfold read
  split_ifs with h
  · exact a _ (fun t => (p t).property)
  · rfl

variable (D : OpenPair U V) (a : Agree r g V)
include D a in
theorem consistent : ∀ i, ∃ q : Rule (D.atlas.patch i) F,
    ∀ p : C(I,D.atlas.patch i), read r g ((inc _).comp p) = q.val p := by
  intro i
  cases i
  · exact ⟨r,onU r g⟩
  · exact ⟨potential (fun t : V => g t.val),onV r g a⟩

def joined (D : OpenPair U V) (a : Agree r g V) : Weight D.atlas F :=
  D.assemble (read r g) (consistent r g D a)

theorem first (p : C(I,U)) : (joined r g D a).total ((inc U).comp p) = r.val p := by
  rw [Weight.one_patch _ _ ⟨false,fun t => (p t).property⟩]
  exact onU r g p

theorem second (p : C(I,V)) :
    (joined r g D a).total ((inc V).comp p) = (g (p 0).val)⁻¹ * g (p 1).val := by
  rw [Weight.one_patch _ _ ⟨true,fun t => (p t).property⟩]
  exact onV r g a p
end Join

open CategoryTheory

/-- Relative extension with an explicit formula for the value on a crossing.
The frame is normalized at the basepoint. -/
theorem extend_rule (D : OpenPair U V) {o : U} (τ : Frame o)
    (unit : τ o = 𝟙 _) (f : Pi1 o →* F) (g : X → F)
    (h : Join.Agree (readFrame τ f) g V) :
    ∃ (q : Pi1 ((inc U) o) →* F) (w : Weight D.atlas F),
      q.comp (induced (inc U) o) = f ∧ q = w.hol ((inc U) o) ∧
      (∀ p : C(I,U), w.total ((inc U).comp p) = f (label τ p)) ∧
      ∀ p : C(I,V), w.total ((inc V).comp p) = (g (p 0).val)⁻¹ * g (p 1).val := by
  let w := Join.joined (readFrame τ f) g D h
  refine ⟨w.hol _,w,?_,rfl,Join.first _ _ D h,Join.second _ _ D h⟩
  apply MonoidHom.ext
  intro t
  obtain ⟨p,rfl⟩ := loop_rep t
  change w.total ((inc U).comp p.toContinuousMap) = f (loop p)
  have e : w.total ((inc U).comp p.toContinuousMap) = f (label τ p.toContinuousMap) :=
    Join.first _ _ D h _
  rw [e,label_loop τ unit]

end BK.Geo.Grid

