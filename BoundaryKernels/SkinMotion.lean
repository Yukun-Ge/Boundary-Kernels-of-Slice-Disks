import BoundaryKernels.SkinFamilies

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
def unitSphere : Sphere (Multiplicative ℤ) :=
  ⟨Multiplicative.ofAdd 1,MonoidHom.id _,rfl⟩

lemma unit_reverse {G : Type} [Group G] (m : G) :
    (unitSphere.includeOld m).comp (unitSphere.retract m) = MonoidHom.id _ := by
  refine Push.unique (mer m) (mer unitSphere.m) rfl ?_
  refine MonoidHom.ext fun k => ?_
  change Push.left (mer m) (mer unitSphere.m) (mer m k) =
    Push.right (mer m) (mer unitSphere.m) k
  exact (Push.glue _ _ k).trans (congrArg _ (unitSphere.mer_section k))

def unitEquiv {G : Type} [Group G] (m : G) : unitSphere.SumGroup m ≃* G where
  toFun := unitSphere.retract m
  invFun := unitSphere.includeOld m
  left_inv x := DFunLike.congr_fun (unit_reverse m) x
  right_inv _ := rfl
  map_mul' := map_mul _

lemma stable {B C G H : Type} [Group B] [Group C] [Group G] [Group H]
    {i : B →* G} {j : C →* H} (a : B ≃* C) (f : G ≃* H)
    (e : ∀ x, f (i x) = j (a x)) (m : G) (n : H) : StableIso i j m n :=
  ⟨_,_,inferInstance,inferInstance,unitSphere,unitSphere,a,
    ((unitEquiv m).trans f).trans (unitEquiv n).symm,
    fun t => congrArg (unitSphere.includeOld n) (e t)⟩

namespace Seed
variable {O : Set E} (X Z : Seed O) [PathConnectedSpace O] (x : O)
theorem carries.stableIso (e : X.carries Z) (m n) :
    StableIso (X.arrow x) (Z.arrow x) m n := by
  obtain ⟨f,h,k⟩ := e
  let u := f.subtype (p:=fun p => p ∉ X.setBall) (q:=fun p => p ∉ Z.setBall)
    (fun p => not_congr (k p))
  let r : Pair.Rim S3 X.setBall ≃ₜ Pair.Rim S3 Z.setBall :=
    f.subtype (fun p => and_congr (h p) (not_congr (k p)))
  let v := (X.innerHome.trans u).trans Z.innerHome.symm
  let a := (X.rimHome.trans r).trans Z.rimHome.symm
  letI := (rim_isom X.c.trace X.good.1).1
  let y := foot O x
  let t := Grid.based y (a y)
  let α := (MulEquiv.ofBijective _ (homeo_bij a y)).trans (along t)
  let β := (MulEquiv.ofBijective _ (homeo_bij v (X.edgeMap y))).trans
    (along (travel Z.edgeMap t))
  refine stable α β (fun w => ?_) m n
  change along (travel Z.edgeMap t) (induced (v : C(↥(exterior X.c.core),↥(exterior Z.c.core))) (X.edgeMap y) (induced X.edgeMap y w)) =
    induced Z.edgeMap y (along t (induced (a : C(↥(sphere O),↥(sphere O))) y w))
  rw [along_map,←induced_comp]
  exact congrArg (along (travel Z.edgeMap t))
    (induced_comp (a : C(↥(sphere O),↥(sphere O))) Z.edgeMap y w)
end Seed
end Ball

end BK.Geo.Skin
