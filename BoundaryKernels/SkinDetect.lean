import BoundaryKernels.SkinMain
import BoundaryKernels.RoundedTower
import BoundaryKernels.RoundedTests
import BoundaryKernels.Ambient

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split
variable {O : Set E} [PathConnectedSpace O]
namespace Seed
variable (X : Seed O) (x : O)
def rim (X : Seed O) (x : O) : Pi1 x ≃* Pi1 (foot O x) := MulEquiv.ofBijective _ (common X x)
lemma kernels (Z : Seed O) (h : (X.raw x).ker = (Z.raw x).ker) :
    (X.arrow x).ker = (Z.arrow x).ker := by
  ext t
  obtain ⟨u,rfl⟩ := (common X x).2 t
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,←triangle,←triangle,
    MulEquiv.map_eq_one_iff,MulEquiv.map_eq_one_iff]
  exact SetLike.ext_iff.mp h u

lemma blocked (T : Type) [Group T] :
    Blocked (X.raw x) T ↔ Blocked (X.arrow x) T := by
  refine ⟨BK.transport (X.rim x) (X.bulk x) (X.triangle x),
    BK.transport (X.rim x).symm (X.bulk x).symm ?_⟩
  intro v
  obtain ⟨u,rfl⟩ := (X.rim x).surjective v
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_eq]
  exact (X.triangle x u).symm

lemma counts (T : Type) [Group T] : defect (X.arrow x) T = defect (X.raw x) T := by
  let e : Failures (X.raw x) T ≃ Failures (X.arrow x) T :=
    failureEquiv (X.rim x) (X.bulk x) (X.triangle x)
  exact Nat.card_congr e.symm
lemma least {n : ℕ} (h : LeastOrder (X.raw x) n) : LeastOrder (X.arrow x) n := by
  obtain ⟨⟨T,g,f,q,v⟩,m⟩ := h
  exact ⟨⟨T,g,f,q,(X.blocked x T).mp v⟩,fun S _ _ p u => m S p ((X.blocked x S).mpr u)⟩

lemma extend {F : Type} [Group F] (ρ : Pi1 (foot O x) →* F) :
    Extends (X.arrow x) ρ ↔ Extends (X.raw x) (ρ.comp (induced (foot O) x)) := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.comp (X.bulk x).toMonoidHom,MonoidHom.ext fun u => congrArg q (X.triangle x u)⟩
  rintro ⟨q,e⟩
  refine ⟨q.comp (X.bulk x).symm.toMonoidHom,MonoidHom.ext fun v => ?_⟩
  obtain ⟨u,rfl⟩ := (common X x).2 v
  change q ((X.bulk x).symm (X.arrow x _)) = _
  rw [←triangle,MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun e u

lemma pull {C K : Type} [Group C] [Group K] {i : C →* K} {z : K}
    (u : Pi1 x) (h : StableIso (X.arrow x) i (X.arrow x (induced (foot O) x u)) z) :
    StableIso (X.raw x) i (X.raw x u) z := by
  rw [←triangle] at h
  obtain ⟨S,T,gs,gt,s,t,p,q,k⟩ := h
  obtain ⟨f,hf,_⟩ := Push.match_amalg (mer (X.raw x u)) (mer s.m)
    (mer (X.bulk x (X.raw x u))) (mer s.m) (MulEquiv.refl _) (X.bulk x)
    (MulEquiv.refl _) (fun t => map_zpow _ _ t.toAdd) (fun _ => rfl)
  refine ⟨S,T,gs,gt,s,t,(X.rim x).trans p,f.trans q,fun v => ?_⟩
  have e : f (s.stabilize (X.raw x u) (X.raw x) v) =
      s.stabilize (X.bulk x (X.raw x u)) (X.arrow x) (induced (foot O) x v) :=
    (hf _).trans (congrArg _ (X.triangle x v))
  exact (congrArg q e).trans (k _)
end Seed
end Ball

end BK.Geo.Skin
