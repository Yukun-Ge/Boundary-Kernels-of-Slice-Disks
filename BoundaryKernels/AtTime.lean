import BoundaryKernels.Slab

/-! van Kampen with both literal time-level inclusions. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cut
open Grid Strip

variable {X : Type} [TopologicalSpace X] (s : Step X)

def old : C(s.Z,s.A) := ⟨fun x => ⟨x.val,s.za x.property⟩,by fun_prop⟩
def new : C(s.Z,s.B) := ⟨fun x => ⟨x.val,s.zb x.property⟩,by fun_prop⟩
abbrev beginAt := (lower s).collar.arrow
abbrev endAt := (upper s).collar.arrow

variable [PathConnectedSpace s.A] [PathConnectedSpace s.B] [PathConnectedSpace s.Z]
theorem join (z : s.Z) :
    ∃ (e : Push.Amalg (induced (old s) z) (induced (new s) z) ≃* Pi1 (endAt s (new s z)))
      (d : Pi1 (beginAt s (old s z)) ≃* Pi1 (endAt s (new s z))),
      (∀ x, e (Push.left _ _ x) = d (induced (beginAt s) (old s z) x)) ∧
      ∀ y, e (Push.right _ _ y) = induced (endAt s) (new s z) y := by
  let l := (lower s).collar
  let r := (upper s).collar
  let t := (central s).collar
  let v := t.core z
  letI := Bridge.connected l
  letI := Bridge.connected r
  letI := Bridge.connected t
  have A : l.ret.comp ((lhs _ _).comp t.core) = old s := rfl
  have B : r.ret.comp ((rhs _ _).comp t.core) = new s := rfl
  obtain ⟨u,e,h₁,g₁⟩ := Bridge.align (old s) l _ A z
  obtain ⟨w,d,h₂,g₂⟩ := Bridge.align (new s) r _ B z
  obtain ⟨q,m,n⟩ := Push.match_amalg (induced (old s) z) (induced (new s) z)
    (seam v) (rightSeam v) (t.equiv z) u w
    (fun x => (h₁ x).trans (induced_comp t.core (lhs _ _) z x))
    (fun x => (h₂ x).trans (induced_comp t.core (rhs _ _) z x))
  let k := pushout (atlas s) v
  refine ⟨(q.trans k).trans d.symm, e.trans d.symm,?_,?_⟩
  · intro x
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,m]
    exact congrArg d.symm (g₁ x).symm
  · intro y
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,n]
    exact d.symm_apply_eq.mpr (g₂ y).symm

omit [PathConnectedSpace s.Z] in
theorem connected (z : s.Z) : PathConnectedSpace (body s) := by
  letI := Bridge.connected (lower s).collar
  letI := Bridge.connected (upper s).collar
  exact connected_join (atlas s) ((central s).collar.core z)

section
variable {A G H : Type} [Group A] [Group G] [Group H] (l : A →* G) (r : A →* H)
theorem fromRight (h : Function.Surjective l) : Function.Surjective (Push.right l r) := by
  let Q := (Push.right l r).range
  have q (x : G) : Push.left l r x ∈ Q := by
    obtain ⟨t,rfl⟩ := h x
    exact ⟨r t,(Push.glue l r t).symm⟩
  let f := (Push.left l r).codRestrict Q q
  let g := (Push.right l r).rangeRestrict
  let w := Push.descend l r f g (fun t => Subtype.ext (Push.glue _ _ _))
  have e : Q.subtype.comp w = MonoidHom.id _ := Push.unique _ _ rfl rfl
  intro a
  obtain ⟨b,hb⟩ := (w a).property
  exact ⟨b,hb.trans (DFunLike.congr_fun e a)⟩

theorem rightIso (h : Function.Bijective l) : Function.Bijective (Push.right l r) := by
  let e := MulEquiv.ofBijective l h
  let f := r.comp e.symm.toMonoidHom
  let w := Push.descend l r f (MonoidHom.id _) (fun t => congrArg r (e.symm_apply_apply t))
  exact ⟨Function.LeftInverse.injective (g:=w) (fun _ => rfl),fromRight l r h.2⟩
end

theorem birth (z : s.Z) (h : Function.Bijective (induced (old s) z)) :
    Function.Bijective (induced (endAt s) (new s z)) ∧
    ∃ d : Pi1 (beginAt s (old s z)) ≃* Pi1 (endAt s (new s z)),
      ∀ t, d (induced (beginAt s) (old s z) (induced (old s) z t)) =
        induced (endAt s) (new s z) (induced (new s) z t) := by
  obtain ⟨e,d,f,g⟩ := join s z
  have eq : induced (endAt s) (new s z) = e.toMonoidHom.comp (Push.right (induced (old s) z)
      (induced (new s) z)) := MonoidHom.ext fun t => (g t).symm
  refine ⟨eq.symm ▸ e.bijective.comp (rightIso _ _ h),d,fun t => ?_⟩
  rw [←f,Push.glue,g]

end BK.Geo.Cut
