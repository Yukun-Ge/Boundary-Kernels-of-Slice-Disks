import BoundaryKernels.MovieSlices
import BoundaryKernels.TimeKernel

/-! Local charts for the whole movie. The old locus is an unmodified
vertical product. For smooth input we use local submanifold charts
only at points excluded from O. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split
def plane (r : E) : D := (r.1.1,r.2)
def Chart (q : E → E) (p : E) : Prop :=
  IsOpenEmbedding q ∧
  (∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ q r ∧ ContDiffAt ℝ ∞ (Function.invFun q) (q r))
def StraightAt (O : Set E) (x : E) : Prop :=
  ∃ (q : E → E) (p : E), Chart q p ∧ q p = x ∧
    ∀ᶠ r in 𝓝 p, q r ∉ O ↔ r.1.2 = 0 ∧ r.1.1 = 0
def SmoothInput (O : Set E) := ∀ x ∉ O, StraightAt O x

lemma id_chart (p : E) : Chart id p := by
  refine ⟨(Homeomorph.refl E).isOpenEmbedding,?_⟩
  have e : Function.invFun (id : E → E) = id :=
    funext fun r => Function.leftInverse_invFun Function.injective_id r
  rw [e]
  exact Eventually.of_forall fun _ => ⟨contDiffAt_id,contDiffAt_id⟩

lemma axisInput : SmoothInput axisFree := by
  intro x _
  refine ⟨id,x,id_chart _,rfl,Eventually.of_forall fun r => ?_⟩
  simp [axisFree,and_comm]

lemma home_chart (p : E) : Chart home p := by
  refine ⟨home.isOpenEmbedding,?_⟩
  have e : Function.invFun home = home.symm := by
    funext x
    obtain ⟨y,rfl⟩ := home.surjective x
    rw [Function.leftInverse_invFun home.injective,home.symm_apply_apply]
  rw [e]
  have h : ContDiff ℝ ∞ home :=
    ((contDiff_const.add contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd
  have j : ContDiff ℝ ∞ home.symm :=
    ((contDiff_fst.fst.sub contDiff_const).prodMk contDiff_fst.snd).prodMk contDiff_snd
  exact Eventually.of_forall fun _ => ⟨h.contDiffAt,j.contDiffAt⟩

lemma box_chart {Ω : Set E} {a : Cuff.Box Ω} (g : Tubular.SmoothBox a)
    {p : E} (u : p ∈ Cuff.tile) : Chart a.q p := by
  obtain ⟨V,v,m,h,k,l,_⟩ := g
  refine ⟨a.emb,?_⟩
  filter_upwards [v.mem_nhds (m u)] with r hr
  exact ⟨k.contDiffAt (v.mem_nhds hr),l.contDiffAt (h.mem_nhds (mem_image_of_mem _ hr))⟩

def ProductAt (S : Set P) (x : E) :=
  ∃ (q : E → E) (p : E), Chart q p ∧ q p = x ∧
    ∀ᶠ r in 𝓝 p, ∀ t : I, (q r,t) ∉ S ↔ r.1.2 = 0 ∧ r.1.1 = 0
def ModelAt (S : Set P) (x : E) (c : Size) (i : Bool) (q : E → E) (p : E) :=
  Chart q p ∧ q p = x ∧ Morse c i ∧
    ∀ᶠ r in 𝓝 p, ∀ t : I, (q r,t) ∉ S ↔ r.1.2 = 0 ∧ F c i (plane r,t) = 0
def StaticAt (S : Set P) (x : E) (c : Size) :=
  ∃ p : E, Chart home p ∧ home p = x ∧
    (∀ᶠ r in 𝓝 p, ∀ t : I, (home r,t) ∉ S ↔ r.1.2 = 0 ∧ F c true (plane r,1) = 0) ∧
    ContDiff ℝ ∞ (fun v : D => F c true (v,1)) ∧
    ∀ v : D, F c true (v,1) = 0 → fderiv ℝ (fun v : D => F c true (v,1)) v ≠ 0

lemma frozen (c : Size) (v : D) (e : F c true (v,1) = 0) :
    fderiv ℝ (fun z : D => F c true (z,1)) v ≠ 0 := by
  let f := fun z : D => F c true (z,1)
  have s : ContDiff ℝ ∞ f := (smooth c true).comp (contDiff_id.prodMk contDiff_const)
  intro k
  have d : HasFDerivAt f (0 : D →L[ℝ] ℝ) v := k ▸ (s.differentiable (by simp) v).hasFDerivAt
  have x : fx c true v.1 v.2 1 = 0 :=
    (HasFDerivAt.comp_hasDerivAt (l:=f) (l':=(0:D →L[ℝ] ℝ)) v.1 d ((hasDerivAt_id' v.1).prodMk (hasDerivAt_const _ v.2))).deriv
  have z : fz c true v.1 v.2 1 = 0 :=
    (HasFDerivAt.comp_hasDerivAt (l:=f) (l':=(0:D →L[ℝ] ℝ)) v.2 d ((hasDerivAt_const _ v.1).prodMk (hasDerivAt_id' v.2))).deriv
  have t := ((level_critical c true v.1 v.2 1).mp ⟨e,x,z⟩).2.2
  norm_num at t

variable (c : Size) (w : Width) {O : Set E} (h : Old O) (a : Cuff.Box (space O))

lemma cap_chart {x : E} (m : x ∈ O) :
    ModelAt (capOpen c w h) x c true home (home.symm x) := by
  refine ⟨home_chart _,home.apply_symm_apply _,morse c true,?_⟩
  have l : home (home.symm x) ∈ O := by simpa
  filter_upwards [home.continuous.continuousAt.eventually (h.op.mem_nhds l)] with r hr
  intro t
  change localize (r,t) ∉ capOpen c w h ↔ _
  rw [birth_local,and_iff_right (show home (r,t).1 ∈ O from hr),not_not]
  rfl

lemma cap_vertical {x : E} (m : x ∉ O) :
    ∀ᶠ r in 𝓝 x, ∀ t : I, (r,t) ∈ capOpen c w h ↔ r ∈ O := by
  have n : x.1.1 ≤ 1/2 := le_of_not_gt (fun u => m (h.empty _ u))
  have v : ∀ᶠ r in 𝓝 x, r.1.1 < 1 :=
    continuousAt_fst.fst.eventually (gt_mem_nhds (show x.1.1 < 1 by linarith))
  filter_upwards [v] with r hr
  intro t
  obtain ⟨s,rfl⟩ := home.surjective r
  change 2+s.1.1 < 1 at hr
  have j : 1 < X (s,t) := by change 1 < s.1.1^2;nlinarith
  have k : 0 < birthRd c (s,t) := by
    linarith [barrier c (s,t),lip_gt c j,le_max_left (lip c (X (s,t))) (lip c (Z (s,t)))]
  change localize (s,t) ∈ capOpen c w h ↔ _
  rw [birth_local]
  exact and_iff_left (fun b => k.ne' b.2)

lemma vertical_chart {x : E} (m : StraightAt O x) (S : Set P)
    (f : ∀ᶠ r in 𝓝 x, ∀ t : I, (r,t) ∈ S ↔ r ∈ O) : ProductAt S x := by
  obtain ⟨q,p,k,rfl,e⟩ := m
  refine ⟨q,p,k,rfl,?_⟩
  filter_upwards [e,k.1.continuous.continuousAt.eventually f] with r hr j
  exact fun t => (not_congr (j t)).trans hr

theorem birth_atlas (h0 : SmoothInput O) (x : E) :
    ProductAt (capOpen c w h) x ∨ ModelAt (capOpen c w h) x c true home (home.symm x) := by
  by_cases e : x ∈ O
  · exact .inr (cap_chart c w h e)
  exact .inl (vertical_chart (h0 x e) _ (cap_vertical c w h e))

include h in
theorem band_atlas (h0 : SmoothInput O) (e : Quiet a c w) (g : Tubular.SmoothBox a) (x : E) :
    ProductAt (saddleOpen c w a) x ∨ StaticAt (saddleOpen c w a) x c ∨
    ∃ p ∈ Cuff.tile, ModelAt (saddleOpen c w a) x c false a.q p := by
  by_cases b : x ∈ a.q '' Cuff.tile
  · obtain ⟨p,hp,rfl⟩ := b
    refine .inr (.inr ⟨p,hp,box_chart g hp,rfl,morse c false,?_⟩)
    filter_upwards [saddle_near c w a e p hp] with r hr
    intro t
    rw [hr,not_not]
    rfl
  have n : ∀ᶠ r in 𝓝 x, r ∉ a.q '' Cuff.tile :=
    (Cuff.compact.image a.emb.continuous).isClosed.isOpen_compl.mem_nhds b
  by_cases k : x ∈ O
  · obtain ⟨d,p,_,j⟩ := cap_chart c w h k
    refine .inr (.inl ⟨_,d,p,?_,(smooth c true).comp (contDiff_id.prodMk contDiff_const),frozen c⟩)
    have m : ∀ᶠ r in 𝓝 (home.symm x), home r ∉ a.q '' Cuff.tile :=
      home.continuous.continuousAt.eventually (by rw [home.apply_symm_apply];exact n)
    filter_upwards [m,j] with r hr v
    exact fun t => (not_congr (unaltered c w h a e hr t)).trans (v 1)
  left
  apply vertical_chart (h0 x k)
  filter_upwards [n,cap_vertical c w h k] with r hr cr
  exact fun t => (unaltered c w h a e hr t).trans (cr 1)
end BK.Geo.Round
