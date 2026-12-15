import BoundaryKernels.SkinInfinity

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Round
def Trace (O : Set E) (A : Set W) := ∀ x, (x,(0:ℝ)) ∉ A ↔ x ∈ O
def link (O : Set E) : Set W := turn '' {x : W | x.2 = 0 ∧ x.1 ∉ O}
def sphere (O : Set E) : Set W := {p | Q p = 1 ∧ p ∉ link O}
def exterior (A : Set W) : Set W := {p | Q p ≤ 1 ∧ p ∉ turn '' A}

variable {O : Set E} {A : Set W} {d : C(Disc,W)} (h : Trace O A)
lemma south_mem (O : Set E) : south ∈ sphere O := by
  refine ⟨by norm_num [Q,south],?_⟩
  rintro ⟨x,⟨v,_⟩,m⟩
  exact avoids (above v.ge) m

include h in
theorem trace_eq (δ : ProperDisk A d) {p : W} (k : Q p = 1) : p ∈ turn '' A ↔ p ∈ link O := by
  constructor
  · rintro ⟨x,v,rfl⟩
    have n := above (above_disk δ _ v)
    have e := (bounds n).2.1.mp k
    refine ⟨x,⟨e,fun t => (h _).mpr t ?_⟩,rfl⟩
    rwa [←e,Prod.mk.eta]
  rintro ⟨x,⟨e,g⟩,rfl⟩
  refine ⟨x,?_,rfl⟩
  have k : (x.1,(0:ℝ)) ∈ A := not_not.mp (fun m => g ((h _).mp m))
  rwa [←e,Prod.mk.eta] at k

def flatRim (h : Trace O A) : ↥O ≃ₜ H true A where
  toFun x := ⟨(x.val,0),⟨le_rfl,fun _ => rfl⟩,(h _).mpr x.property⟩
  invFun p := ⟨p.val.1,(h _).mp (by rw [←p.property.1.2 rfl,Prod.mk.eta];exact p.property.2)⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (p.property.1.2 rfl).symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def flatInside (A : Set W) : ↥(outsideSet A) ≃ₜ H false A :=
  Homeomorph.setCongr (by ext p;simp [H,side,outsideSet])

def sphereHome (h : Trace O A) (δ : ProperDisk A d) : ↥(Y true A) ≃ₜ sphere O :=
  Homeomorph.setCongr (by
    ext p
    refine ⟨fun u => ⟨u.1.2 rfl,fun v => u.2 ((trace_eq h δ (u.1.2 rfl)).mpr v)⟩,
      fun u => ⟨⟨u.1.le,fun _ => u.1⟩,fun v => u.2 ((trace_eq h δ u.1).mp v)⟩⟩)

def ballHome (A : Set W) : ↥(Y false A) ≃ₜ exterior A :=
  Homeomorph.setCongr (by ext p;simp [Y,quad,exterior])

def foot (O : Set E) : C(↥O,↥(sphere O)) where
  toFun x := by
    have n := above (p:=(x.val,0)) le_rfl
    refine ⟨turn (x.val,0),(bounds n).2.1.mpr rfl,?_⟩
    rintro ⟨p,⟨e,k⟩,w⟩
    exact k (by rw [inject (above e.ge) n w];exact x.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x =>
      (cont (above (p:=(x.val,0)) le_rfl)).comp (f:=fun z : O => (z.val,(0:ℝ))) (by fun_prop)

def base (h : Trace O A) : C(↥O,↥(outsideSet A)) where
  toFun x := ⟨(x.val,0),le_rfl,(h _).mpr x.property⟩
  continuous_toFun := by fun_prop

def pushIn (δ : ProperDisk A d) : C(↥(outsideSet A),↥(exterior A)) :=
  (ballHome A : C(↥(Y false A),↥(exterior A))).comp
    ((outmap false δ).comp (flatInside A : C(↥(outsideSet A),↥(H false A))))

def inclusion (h : Trace O A) (δ : ProperDisk A d) : C(↥(sphere O),↥(exterior A)) where
  toFun y := ⟨y.val,y.property.1.le,fun w => y.property.2 ((trace_eq h δ y.property.1).mp w)⟩
  continuous_toFun := by fun_prop

theorem commutes (δ : ProperDisk A d) (x : O) (a : Pi1 x) :
    induced (pushIn δ) (base h x) (induced (base h) x a) =
      induced (inclusion h δ) (foot O x) (induced (foot O) x a) := by
  rw [←induced_comp,←induced_comp]
  rfl

end Ball

end BK.Geo.Skin
