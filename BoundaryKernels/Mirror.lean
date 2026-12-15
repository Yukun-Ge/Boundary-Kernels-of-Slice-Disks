import BoundaryKernels.Disc
import BoundaryKernels.BaseChange

/-! Attach the free edge and the disc before capping, then reflect along
any connected middle face with surjective fundamental group map.
All the cylinders and their covers are constructed here. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

variable [PathConnectedSpace X] (x : X) (r : Attach.Pre (Pi1 x))

def rep : Path (incl x x) (incl x x) :=
  Classical.choose (loop_rep (substitute (induced (incl x) x) (meridian x) r))
abbrev Trace := Cone (trace (rep x r))
abbrev top := pole (trace (rep x r))
def lower : C(X,Trace x r) := (top x r).comp (incl x)

theorem forward :
    ∃ e : presented r ≃* Pi1 (lower x r x), ∀ t, e (old r t) = induced (lower x r) x t := by
  letI := whole (roots x)
  have h := attach_loop (rep x r)
  have e : loop (rep x r) = substitute (induced (incl x) x) (meridian x) r :=
    Classical.choose_spec (loop_rep (substitute (induced (incl x) x) (meridian x) r))
  rw [e] at h
  obtain ⟨q,hq⟩ := presentation _ _ (addFree x).1 (addFree x).2 _ r h
  exact ⟨q,fun t => (hq t).trans (induced_comp _ _ _ _).symm⟩

theorem trace_pc : PathConnectedSpace (Trace x r) := by
  letI := whole (roots x)
  exact whole _

theorem top_onto : Function.Surjective (induced (top x r) (incl x x)) := by
  letI := whole (roots x)
  exact onto _ _

variable [PathConnectedSpace Y] [PathConnectedSpace K]

def fold : C(J b b,Y) :=
  glue b b (ContinuousMap.id _) (ContinuousMap.id _) (b.comp ⟨Prod.fst,continuous_fst⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- There is a literal continuous fold, so injectivity is immediate.
Surjectivity at the marked endpoint uses the computed pushout. -/
theorem reflected (z : K) (hb : Function.Surjective (induced b z)) (y : Y) :
    Function.Bijective (induced (R b b) y) := by
  refine ⟨split_inj _ (fold b) (ContinuousMap.ext fun _ => rfl) _,?_⟩
  apply move_surj _ (based y (b z))
  obtain ⟨e,_,_,hr⟩ := join b b z
  intro a
  obtain ⟨u,rfl⟩ := e.surjective a
  let d := Push.doubleEquiv _ hb
  have ee : Push.right (induced b z) (induced b z) (d u) = u := by
    rw [←Push.ends_agree _ hb]
    exact d.symm_apply_apply _
  exact ⟨d u,(hr _).symm.trans (congrArg e ee)⟩

variable (i : C(X,Y))
/-- Compute the marked boundary arrow after attaching a space whose
uncapped map carries the stated relative presentation. -/
theorem cap_trace {Q : Type} [TopologicalSpace Q] [PathConnectedSpace Q] (k : C(X,Q))
    (e : presented r ≃* Pi1 (k x)) (h : ∀ t, e (old r t) = induced k x t) :
    ∃ E : presented (cap (induced i x) r) ≃* Pi1 (((R i k).comp k) x),
      ∀ t, E (old _ (induced i x t)) = induced ((R i k).comp k) x t := by
  obtain ⟨p,_,hp⟩ := capping (induced i x) r
  obtain ⟨q,_,hq⟩ := Push.match_amalg (induced i x) (old r) (induced i x) (induced k x)
    (MulEquiv.refl _) (MulEquiv.refl _) e (fun _ => rfl) h
  obtain ⟨d,_,_,hd⟩ := join i k x
  refine ⟨(p.trans q).trans d,fun t => ?_⟩
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,hp,hq,h]
  exact (hd _).trans (induced_comp _ _ _ _).symm

/-- A general choice of middle space, for transfer to concrete models. -/
theorem mirror (b : C(K,Trace x r)) (z : K) (hb : Function.Surjective (induced b z)) :
    let k := (R b b).comp (lower x r)
    ∃ E : presented (cap (induced i x) r) ≃* Pi1 (((R i k).comp k) x),
      ∀ t, E (old _ (induced i x t)) = induced ((R i k).comp k) x t := by
  letI := trace_pc x r
  letI := joint b b z
  obtain ⟨e,he⟩ := forward x r
  let d := MulEquiv.ofBijective _ (reflected b z hb (lower x r x))
  exact cap_trace x r i _ (e.trans d) (fun t => by rw [MulEquiv.trans_apply,he]
                                                   exact (induced_comp _ _ _ _).symm)

abbrev reflectedEnd := (R (top x r) (top x r)).comp (lower x r)
abbrev Space := J i (reflectedEnd x r)
def boundary : C(X,Space x r i) := (R i (reflectedEnd x r)).comp (reflectedEnd x r)

/-- No input covers, attaching annuli, surjectivity or precomputed
fundamental group of a new space. The middle is the free-edge stage.
This is a relative cell model, not an identification with a disk exterior. -/
theorem realize :
    ∃ E : presented (cap (induced i x) r) ≃* Pi1 (boundary x r i x),
      ∀ t, E (old _ (induced i x t)) = induced (boundary x r i) x t := by
  letI := whole (roots x)
  exact mirror x r i (top x r) (incl x x) (top_onto x r)
end BK.Geo.Bridge
