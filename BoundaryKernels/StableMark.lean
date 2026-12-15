import BoundaryKernels.Marking
import BoundaryKernels.Tower

/-! Change the codomain of a stabilized map, keeping its marking. -/
namespace BK.Geo.Split
variable {B G H C K S : Type} [Group B] [Group G] [Group H] [Group C] [Group K] [Group S]
  {u : B →* G} {v : B →* H} {a : C →* K}

theorem withSphere (e : G ≃* H) (he : ∀ t, e (u t) = v t) (s : Sphere S) (m : G) :
    ∃ f : s.SumGroup m ≃* s.SumGroup (e m), ∀ t, f (s.stabilize m u t) = s.stabilize (e m) v t := by
  obtain ⟨f,hf,_⟩ := Push.match_amalg (mer m) (mer s.m) (mer (e m)) (mer s.m)
    (MulEquiv.refl _) e (MulEquiv.refl _) (fun t => map_zpow e m t.toAdd) (fun _ => rfl)
  exact ⟨f,fun t => (hf _).trans (congrArg (s.includeOld (e m)) (he t))⟩

theorem Same.pull (h : Same u v) (b : B) {n : K} (E : StableIso v a (v b) n) :
    StableIso u a (u b) n := by
  obtain ⟨e,he⟩ := h
  rw [←he] at E
  obtain ⟨S',T',gs,gt,s,t,p,q,hq⟩ := E
  obtain ⟨f,hf⟩ := withSphere e he s (u b)
  exact ⟨S',T',gs,gt,s,t,p,f.trans q,fun z => (congrArg q (hf z)).trans (hq z)⟩

theorem Same.pair {c : C →* S} (h : Same u v) (k : Same a c) (b : B) (d : C)
    (E : StableIso v c (v b) (c d)) : StableIso u a (u b) (a d) :=
  (k.pull d (h.pull b E).flip).flip

end BK.Geo.Split
