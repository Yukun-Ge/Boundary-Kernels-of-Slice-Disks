import BoundaryKernels.Through

/-! The actual outgoing face for the double is the complement after
surgery. Cap along the original unslit space, with its original map. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable (a : Cuff.Box (space O))

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
abbrev double := Bridge.J (upper h a) (upper h a)
abbrev other := Bridge.R (upper h a) (upper h a)
def back : C(↥O,double h a) := (other h a).comp (lower h a)

variable {Y : Type} [TopologicalSpace Y] (i : C(↥O,Y))
abbrev closed := Bridge.J i (back h a)
def finalMap : C(↥O,closed h a i) := (Bridge.R i (back h a)).comp (back h a)
abbrev boundaryGroup := induced i (anchorOld h j)
abbrev boundaryEnd := induced (finalMap h a i) (anchorOld h j)

theorem shift {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (k : C(P,Q))
    {x y : P} (p : Route x y) {m : Pi1 y} (hv : Saddle (induced k y) m) :
    Saddle (induced k x) (along p m) := by
  apply Change.saddle (g:=induced k y) (along p).symm (along (travel k p)).symm
  · intro t
    apply (along (travel k p)).symm_apply_eq.mpr
    rw [←along_map,MulEquiv.apply_symm_apply]
  · rw [MulEquiv.symm_apply_apply]
    exact hv

variable [PathConnectedSpace O]
  (v : Route (o h j).val a.bottom) (r : Attach.Pre (Pi1 (o h j)))

omit [PathConnectedSpace O] in
theorem flip_rel {G H : Type} [Group G] [Group H] {u : G →* H} {m : G}
    (b : Saddle u m) : Saddle u m⁻¹ := by
  refine ⟨b.1,b.2.trans (le_antisymm ?_ ?_)⟩
  · apply Subgroup.normalClosure_le_normal
    apply singleton_subset_iff.mpr
    exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_normalClosure (mem_singleton _))
  · apply Subgroup.normalClosure_le_normal
    apply singleton_subset_iff.mpr
    exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure (mem_singleton _))

theorem forward (hr : identify h j r = (along v a.rel)⁻¹) :
    ∃ e : presented r ≃* Pi1 (lower h a (anchorOld h j)),
      ∀ t, e (old r t) = leftAt h j a (induced (forget O) (o h j) t) := by
  letI := pc_new h j
  have H := flip_rel (shift a.initial v a.handle.2.2.1)
  rw [←hr] at H
  obtain ⟨e,he⟩ := presentation _ _ (birth h j).1 (birth h j).2 _ r H
  obtain ⟨hb,d,hd⟩ := seam_iso h j a
  let f := MulEquiv.ofBijective _ hb
  refine ⟨(e.trans f).trans d.symm,fun t => d.symm_apply_eq.mpr ?_⟩
  exact (congrArg f (he t)).trans (hd _).symm

theorem mirrored (hr : identify h j r = (along v a.rel)⁻¹) :
    ∃ e : presented r ≃* Pi1 (back h a (anchorOld h j)),
      ∀ t, e (old r t) =
        induced (back h a) (anchorOld h j) (induced (forget O) (o h j) t) := by
  letI := pc_new h j
  letI := a.handle.2.1
  letI := stage_pc h j a
  obtain ⟨e,he⟩ := forward h j a v r hr
  let f := MulEquiv.ofBijective _ (Bridge.reflected (upper h a) a.top
    (upper_onto h j a) (lower h a (anchorOld h j)))
  refine ⟨e.trans f,fun t => ?_⟩
  rw [MulEquiv.trans_apply,he]
  exact (induced_comp (lower h a) (other h a) _ _).symm

variable [PathConnectedSpace Y]
theorem capped (hr : identify h j r = (along v a.rel)⁻¹) :
    ∃ e : presented (cap (induced (i.comp (forget O)) (o h j)) r)
        ≃* Pi1 (finalMap h a i (anchorOld h j)),
      ∀ t, e (old _ (boundaryGroup h j i t)) = boundaryEnd h j a i t := by
  letI := pc_new h j
  letI := stage_pc h j a
  letI := Bridge.joint (upper h a) (upper h a) a.top
  let x := o h j
  let f := induced (i.comp (forget O)) x
  let b := boundaryGroup h j i
  let k := induced (back h a) (anchorOld h j)
  obtain ⟨e,he⟩ := mirrored h j a v r hr
  let w := MulEquiv.ofBijective _ (unchanged h x)
  obtain ⟨p,_,hp⟩ := capping f r
  obtain ⟨q,_,hq⟩ := Push.match_amalg f (old r) b k w (MulEquiv.refl _) e
    (induced_comp (forget O) i x) he
  obtain ⟨d,_,_,hd⟩ := Bridge.join i (back h a) (anchorOld h j)
  refine ⟨(p.trans q).trans d,fun t => ?_⟩
  obtain ⟨u,rfl⟩ := w.surjective t
  have le : boundaryGroup h j i (w u) = f u := (induced_comp (forget O) i x u).symm
  rw [le,MulEquiv.trans_apply,MulEquiv.trans_apply,hp,hq,he]
  exact (hd _).trans (induced_comp (back h a) (Bridge.R i (back h a)) _ _).symm
end BK.Geo.Split
