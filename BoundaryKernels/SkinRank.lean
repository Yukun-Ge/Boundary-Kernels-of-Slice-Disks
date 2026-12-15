import BoundaryKernels.SkinDisk

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

/- Smooth embedded surfaces via independent pairs of equations in the ambient space. -/
def RegularAt (S : Set W) (p : W) : Prop :=
  ∃ f : W → D, (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) ∧
    Surjective (fderiv ℝ f p) ∧ ∀ᶠ x in 𝓝 p, x ∈ S ↔ f x = 0

lemma RegularAt.localize {S T : Set W} {p : W} (h : RegularAt T p)
    (k : ∀ᶠ r in 𝓝 p, r ∈ S ↔ r ∈ T) : RegularAt S p := by
  obtain ⟨f,g,u,m⟩ := h
  refine ⟨f,g,u,?_⟩
  filter_upwards [k,m] with r v z
  exact v.trans z

lemma through {S T : Set W} {p : W} {q i : W → W}
    (o : IsOpenEmbedding q) (v : LeftInverse i q)
    (k : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ i (q x))
    (e : ∀ᶠ x in 𝓝 p, q x ∈ S ↔ x ∈ T) (h : RegularAt T p) :
    RegularAt S (q p) := by
  obtain ⟨f,m,b,g⟩ := h
  have a : ∀ᶠ x in 𝓝 (q p), ContDiffAt ℝ ∞ (f ∘ i) x := by
    rw [←o.map_nhds_eq,eventually_map]
    filter_upwards [k,m] with x j l
    apply ContDiffAt.comp _ _ j.2
    rw [v x];exact l
  refine ⟨f ∘ i,a,?_,?_⟩
  · have t : (f ∘ i) ∘ q = f := funext fun x => congrArg f (v x)
    have z := fderiv_comp p (a.self_of_nhds.differentiableAt (by simp))
      (k.self_of_nhds.1.differentiableAt (by simp))
    rw [t] at z
    intro y
    obtain ⟨x,rfl⟩ := b y
    rw [z]
    exact ⟨_,rfl⟩
  rw [←o.map_nhds_eq,eventually_map]
  filter_upwards [e,g] with x j l
  simp only [comp_apply,v x]
  exact j.trans l

lemma transfer {S T : Set W} {p : W} (q : W ≃ₜ W)
    (s : ContDiff ℝ ∞ q) (b : ContDiff ℝ ∞ q.symm)
    (e : ∀ᶠ x in 𝓝 p, q x ∈ S ↔ x ∈ T) (h : RegularAt T p) :
    RegularAt S (q p) :=
  through q.isOpenEmbedding q.left_inv
    (Eventually.of_forall fun _ => ⟨s.contDiffAt,b.contDiffAt⟩) e h

abbrev U := D × ℝ
def piX := ContinuousLinearMap.fst ℝ E ℝ
def piT := ContinuousLinearMap.snd ℝ E ℝ
def piU : W →L[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.fst ℝ D ℝ)).comp piX
def piY : W →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.fst ℝ D ℝ)).comp piX
def piZ : W →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ D ℝ).comp piX
def slice : W →L[ℝ] U := (piU.prod piZ).prod piT
def locus (f : U → ℝ) : Set W := {x | x.1.1.2 = 0 ∧ f (Round.plane x.1,x.2) = 0}
lemma paired {f : U → ℝ} (c : ContDiff ℝ ∞ f) (p : W)
    (i : fderiv ℝ f (slice p) ≠ 0) : RegularAt (locus f) p := by
  let g := fun x => (piY x,f (slice x))
  have b : ContDiff ℝ ∞ g := piY.contDiff.prodMk (c.comp slice.contDiff)
  refine ⟨g,Eventually.of_forall fun _ => b.contDiffAt,?_,Eventually.of_forall fun _ => (Prod.ext_iff (x := g _) (y := 0)).symm⟩
  have a := piY.hasFDerivAt.prodMk (((c.differentiable (by simp)) _).hasFDerivAt.comp p slice.hasFDerivAt)
  change HasFDerivAt g _ p at a
  rw [a.fderiv]
  let l := fderiv ℝ f (slice p)
  obtain ⟨w,hw⟩ : ∃ w, l w ≠ 0 := by
    by_contra hn
    exact i (ContinuousLinearMap.ext fun u => not_ne_iff.mp fun e => hn ⟨u,e⟩)
  rintro ⟨x,y⟩
  let z := (y/l w) • w
  refine ⟨(((z.1.1,x),z.1.2),z.2),Prod.ext rfl ?_⟩
  change l ((y/l w) • w) = y
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]

lemma via_chart {q : E → E} {r : E} (c : Round.Chart q r) (t : ℝ)
    {S : Set W} {f : U → ℝ} (s : ContDiff ℝ ∞ f)
    (k : fderiv ℝ f (Round.plane r,t) ≠ 0)
    (j : ∀ᶠ x in 𝓝 r, ∀ z : ℝ, (q x,z) ∈ S ↔ x.1.2 = 0 ∧ f (Round.plane x,z) = 0) :
    RegularAt S (q r,t) := by
  have v : LeftInverse (Prod.map (invFun q) (id : ℝ → ℝ)) (Prod.map q id) :=
    fun p => Prod.ext (leftInverse_invFun c.1.injective _) rfl
  have a := (show ContinuousAt Prod.fst (r,t) from continuousAt_fst).eventually c.2
  refine through (S:=S) (p:=(r,t)) (c.1.prodMap (Homeomorph.refl ℝ).isOpenEmbedding)
    v ?_ ?_ (paired s (r,t) k)
  · filter_upwards [a] with x h
    exact ⟨(h.1.comp x contDiffAt_fst).prodMk contDiffAt_snd,
      (h.2.comp (q x.1,x.2) contDiffAt_fst).prodMk contDiffAt_snd⟩
  filter_upwards [continuousAt_fst.eventually j] with x k
  exact k _

end BK.Geo.Skin
