import BoundaryKernels.SkinDetect

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
abbrev B4 := {p : W // Q p ≤ 1}
def S3 : Set B4 := {p | Q p.val = 1}

namespace Seed
variable {O : Set E} (X Z : Seed O)
def setBall : Set B4 := {p | p.val ∈ X.locus}
def carries := ∃ f : B4 ≃ₜ B4, Pair.Carries S3 X.setBall Z.setBall f

def rimHome : ↥(sphere O) ≃ₜ Pair.Rim S3 X.setBall where
  toFun x := ⟨⟨x.val,x.property.1.le⟩,x.property.1,
    fun e => x.property.2 ((X.regular.2.1 _ x.property.1).mp e)⟩
  invFun x := ⟨x.val.val,x.property.1,fun e => x.property.2 ((X.regular.2.1 _ x.property.1).mpr e)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def innerHome : ↥(exterior X.c.core) ≃ₜ Pair.Outside X.setBall where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem models : Pair.Models S3 X.setBall X.edgeMap :=
  ⟨X.rimHome,(X.innerHome : C(_, _)),(X.innerHome.symm : C(_, _)),rfl,rfl⟩

lemma carries.flip (e : X.carries Z) : Z.carries X := by
  obtain ⟨f,h,k⟩ := e
  exact ⟨f.symm,fun x => by simpa using (h (f.symm x)).symm,
    fun x => by simpa using (k (f.symm x)).symm⟩

variable [PathConnectedSpace O] (x : O)
lemma carries.transfer (e : X.carries Z) {T : Type} [Group T] :
    Blocked (X.arrow x) T → Blocked (Z.arrow x) T := by
  intro t
  obtain ⟨f,h,k⟩ := e
  let u := f.subtype (p:=fun p => p ∉ X.setBall) (q:=fun p => p ∉ Z.setBall)
    (fun p => not_congr (k p))
  let r : Pair.Rim S3 X.setBall ≃ₜ Pair.Rim S3 Z.setBall :=
    f.subtype (fun p => and_congr (h p) (not_congr (k p)))
  let v := (X.innerHome.trans u).trans Z.innerHome.symm
  let a := (X.rimHome.trans r).trans Z.rimHome.symm
  letI := (rim_isom X.c.trace X.good.1).1
  exact moving (i:=X.edgeMap) (k:=Z.edgeMap) a v rfl (foot O x) (foot O x)
      (PathConnectedSpace.somePath _ _) t

theorem separate {n r : ℕ} (a : LeastOrder (X.arrow x) n) (b : LeastOrder (Z.arrow x) r)
    (nr : n ≠ r) : ¬ X.carries Z := by
  intro e
  apply nr
  apply LeastOrder.unique (i:=Z.arrow x) _ b
  obtain ⟨⟨T,g,f,q,t⟩,l⟩ := a
  exact ⟨⟨T,g,f,q,carries.transfer X Z x e t⟩,fun F _ _ w c =>
    l F w (carries.transfer Z X x (carries.flip X Z e) c)⟩
end Seed
end Ball

end BK.Geo.Skin
