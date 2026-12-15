import BoundaryKernels.MorseGraph

/-! Criticality is the vanishing of the time differential on the kernel
of the differential of the defining equation in the plane y = 0. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable (c : Size) (i : Bool)
def F (p : D × ℝ) := eqn c i p.1.1 p.1.2 p.2
def DF (p : D × ℝ) := fderiv ℝ (F c i) p
def Stationary (p : D × ℝ) := ∀ v, DF c i p v = 0 → v.2 = 0
abbrev o : D × ℝ := (0,1/2)

lemma linear (p v : D × ℝ) : DF c i p v =
    v.1.1 * fx c i p.1.1 p.1.2 p.2 + v.1.2 * fz c i p.1.1 p.1.2 p.2 +
    v.2 * ft c i p.1.1 p.1.2 p.2 := by
  obtain ⟨⟨x,z⟩,t⟩ := p
  let p := ((x,z),t)
  have d : HasFDerivAt (F c i) (DF c i p) p :=
    ((smooth c i).differentiable (by simp) p).hasFDerivAt
  have h : DF c i p ((1,0),0) = fx c i x z t :=
    (d.comp_hasDerivAt x (((hasDerivAt_id' x).prodMk (hasDerivAt_const _ z)).prodMk
      (hasDerivAt_const _ t))).deriv.symm
  have k : DF c i p ((0,1),0) = fz c i x z t :=
    (d.comp_hasDerivAt z (((hasDerivAt_const _ x).prodMk (hasDerivAt_id' z)).prodMk
      (hasDerivAt_const _ t))).deriv.symm
  have l : DF c i p ((0,0),1) = ft c i x z t :=
    (d.comp_hasDerivAt t ((hasDerivAt_const _ (x,z)).prodMk (hasDerivAt_id' t))).deriv.symm
  have r : v.1.1 • (((1,0),0) : D × ℝ) + v.1.2 • (((0,1),0) : D × ℝ) +
      v.2 • (((0,0),1) : D × ℝ) = v := by ext <;> simp
  change DF c i p v = v.1.1 * fx c i x z t + v.1.2 * fz c i x z t + v.2 * ft c i x z t
  conv => lhs;rw [←r,map_add,map_add,map_smul,map_smul,map_smul,h,k,l]
  rfl

theorem regular (p : D × ℝ) (e : F c i p = 0) : DF c i p ≠ 0 := by
  intro h
  obtain ⟨⟨x,z⟩,t⟩ := p
  have k (v : D × ℝ) := (linear c i ((x,z),t) v).symm.trans (DFunLike.congr_fun h v)
  have x0 : fx c i x z t = 0 := by simpa using k ((1,0),0)
  have z0 : fz c i x z t = 0 := by simpa using k ((0,1),0)
  have t0 : ft c i x z t = 0 := by simpa using k ((0,0),1)
  obtain ⟨rfl,rfl,rfl⟩ := (level_critical c i x z t).mp ⟨e,x0,z0⟩
  rw [centre_time] at t0
  split at t0 <;> norm_num at t0

theorem stationary (p : D × ℝ) : F c i p = 0 ∧ Stationary c i p ↔ p = o := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨⟨x,z⟩,t⟩ := p
    have x0 : fx c i x z t = 0 := k ((-ft c i x z t,0),fx c i x z t) (by
      rw [linear];dsimp;ring)
    have z0 : fz c i x z t = 0 := k ((0,-ft c i x z t),fz c i x z t) (by
      rw [linear];dsimp;ring)
    obtain ⟨rfl,rfl,rfl⟩ := (level_critical c i x z t).mp ⟨h,x0,z0⟩
    rfl
  rintro rfl
  obtain ⟨e,b,d⟩ := (level_critical c i 0 0 (1/2)).mpr ⟨rfl,rfl,rfl⟩
  refine ⟨e,fun v h => ?_⟩
  rw [linear] at h
  change v.1.1 * fx c i 0 0 (1/2) + v.1.2 * fz c i 0 0 (1/2) +
    v.2 * ft c i 0 0 (1/2) = 0 at h
  rw [b,d,centre_time] at h
  split at h <;> linarith

def Morse : Prop :=
  ContDiff ℝ ∞ (F c i) ∧
  (∀ p, F c i p = 0 → DF c i p ≠ 0) ∧
  (∀ p, F c i p = 0 ∧ Stationary c i p ↔ p = o) ∧
  (∀ᶠ p in 𝓝 o, F c i p = 0 ↔ p.2 = graph i p.1) ∧
  ContDiffAt ℝ ∞ (graph i) 0 ∧ fderiv ℝ (graph i) 0 = 0 ∧
  Function.Injective (fderiv ℝ (fderiv ℝ (graph i)) 0) ∧
  ∀ v : D, fderiv ℝ (fderiv ℝ (graph i)) 0 v v = (Split.Ends.s i*v.1^2+v.2^2)/2

theorem morse : Morse c i :=
  ⟨smooth c i,regular c i,stationary c i,central_graph i c,gs i,grad_zero i,
    nondegenerate i,signature i⟩
end BK.Geo.Round
