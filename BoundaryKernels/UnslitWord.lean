import BoundaryKernels.MarkedEnds

/-! Use a word in the *original* boundary group. The same chart
works for all caps. Changing the whisker realizes every conjugate. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)
  (b : Room O d) (A : Path (o h j) (far j))
open Monoid.Coprod CategoryTheory

def peripheral := induced (forget O) (o h j) (meridian h j b A)

theorem whisker (z : Pi1 (o h j)) :
    ∃ A' : Path (o h j) (far j), meridian h j b A' = z * meridian h j b A * z⁻¹ := by
  obtain ⟨p,rfl⟩ := loop_rep z
  refine ⟨p.trans A,?_⟩
  unfold meridian mu
  rw [route_trans,along_join]
  exact (Category.assoc (route p) ((along (route A) (loop (oldTriangle j b))) :
    Route (o h j) (o h j)) (Groupoid.inv (route p))).symm

variable [PathConnectedSpace O]
variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (i : C(↥O,Y))
def backWord := cap (MulEquiv.ofBijective _ (unchanged h (o h j))).symm.toMonoidHom

theorem conjugate (z : Pi1 (anchorOld h j)) :
    ∃ A' : Path (o h j) (far j), peripheral h j b A' = z * peripheral h j b A * z⁻¹ := by
  obtain ⟨u,rfl⟩ := (unchanged h (o h j)).2 z
  obtain ⟨p,hp⟩ := whisker h j b A u
  refine ⟨p,?_⟩
  rw [peripheral,hp,map_mul,map_mul,map_inv]
  rfl

omit [PathConnectedSpace Y] [PathConnectedSpace O] in
lemma beta_eq (x : Pi1 (o h j)) :
    beta h j i x = boundaryGroup h j i (induced (forget O) (o h j) x) :=
  induced_comp _ _ _ _

omit [PathConnectedSpace Y] in
lemma backWord_eval (w : Attach.Pre (Pi1 (anchorOld h j))) :
    cap (beta h j i) (backWord h j w) = cap (boundaryGroup h j i) w := by
  have f : (cap (beta h j i)).comp (backWord h j) = cap (boundaryGroup h j i) := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply,backWord,cap,substitute,lift_apply_inl]
      rw [beta_eq]
      have z : induced (forget O) (o h j)
          ((MulEquiv.ofBijective _ (unchanged h (o h j))).symm.toMonoidHom x) = x :=
        (MulEquiv.ofBijective _ (unchanged h (o h j))).apply_symm_apply _
      rw [z];rfl
    · apply FreeGroup.ext_hom
      rintro ⟨⟩
      change cap (beta h j i) (backWord h j Attach.fresh) = cap (boundaryGroup h j i) Attach.fresh
      simp only [backWord,cap,fresh_value]
  exact DFunLike.congr_fun f w

omit [PathConnectedSpace Y] in
lemma unslit_rel (w : Attach.Pre (Pi1 (anchorOld h j))) :
    cap (beta h j i) (wordRel (meridian h j b A) (backWord h j w)) =
    cap (boundaryGroup h j i) (wordRel (peripheral h j b A) w) := by
  simp only [wordRel,map_mul,map_inv,backWord_eval]
  simp only [cap,fresh_value,substitute,lift_apply_inl,MonoidHom.comp_apply]
  rw [beta_eq]
  rfl

lemma rewrite_same {G T B : Type} [Group G] [Group T] [Group B]
    {p : B →* G} {q : B →* T} {u v : Attach.Pre G} (e : u = v)
    (H : Same ((old u).comp p) q) : Same ((old v).comp p) q := by
  subst v
  exact H

def Realized (w : Attach.Pre (Pi1 (anchorOld h j))) (a : Cuff.Box (space O)) : Prop :=
  Marked h j A i (meridian h j b A) (backWord h j w) a ∧
  Same ((old (cap (boundaryGroup h j i) (wordRel (peripheral h j b A) w))).comp
    (boundaryGroup h j i)) (boundaryEnd h j a i)

theorem every_cap (w : Attach.Pre (Pi1 (anchorOld h j))) :
    ∃ a, ∀ {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (k : C(↥O,Z)),
      Realized h j b A k w a := by
  obtain ⟨a,γ,l,r,t,m,S⟩ := draw_marked h j b A (backWord h j w)
  letI := pc_new h j
  refine ⟨a,fun {_} _ _ k => ?_⟩
  have H := fixed_ends h j a A γ l r _ k t m
  refine ⟨⟨⟨γ,l,r,t,m⟩,S,a.handle.2.2.1,upper_onto h j a,H⟩,?_⟩
  exact rewrite_same (unslit_rel h j b A k w) H

theorem unslit (w : Attach.Pre (Pi1 (anchorOld h j))) :
    ∃ a, Realized h j b A i w a := by
  obtain ⟨a,ha⟩ := every_cap h j b A w
  exact ⟨a,ha i⟩

theorem simultaneous :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d),
      ∀ (A : Path (o h j) (far j)) (w : Attach.Pre (Pi1 (anchorOld h j))),
        ∃ a, ∀ {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (k : C(↥O,Z)),
          Realized h j b A k w a := by
  obtain ⟨d,j,b⟩ := room h
  exact ⟨d,j,b,fun A w => every_cap h j b A w⟩

end BK.Geo.Split
