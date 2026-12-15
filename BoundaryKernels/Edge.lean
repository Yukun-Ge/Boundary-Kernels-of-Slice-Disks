import BoundaryKernels.Cone
/-! An actual free edge. The two overlap components contract onto
the midpoints of the half edges. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

abbrev roots (x : X) : C(Bool,X) := ContinuousMap.const Bool x
abbrev Plus (x : X) := Cone (roots x)
abbrev incl (x : X) := pole (roots x)

def feet (a : C(Bool,X)) (b : C(Bool,Y)) : Feet (W a b) :=
  let e := mid a b false
  ⟨e.core,e.ret,e.retract,e.hom,e.start,e.finish,e.fixed⟩

variable (x : X) (y : Y)

def leftLeg (i : Bool) : Path (lhs _ _ ((feet (roots x) (roots y)).root i))
    (leftIn (roots x) (roots y) x) where
  toFun t := ⟨edge (roots x) (roots y) (i,Grid.line half 0 t),mix_high half_high zero_ne_one t⟩
  source' := Subtype.ext (by
    change edge _ _ (i,Grid.line half 0 0) = edge _ _ (i,half)
    rw [at0])
  target' := Subtype.ext (by
    change edge _ _ (i,Grid.line half 0 1) = L _ _ x
    rw [at1,low];rfl)
  continuous_toFun := ((edge _ _).continuous.comp
    (continuous_const.prodMk (Grid.line half 0).continuous)).subtype_mk _

def rightLeg (i : Bool) : Path (rhs _ _ ((feet (roots x) (roots y)).root i))
    (rightIn (roots x) (roots y) y) where
  toFun t := ⟨edge (roots x) (roots y) (i,Grid.line half 1 t),mix_low half_low one_ne_zero t⟩
  source' := Subtype.ext (by
    change edge _ _ (i,Grid.line half 1 0) = edge _ _ (i,half)
    rw [at0])
  target' := Subtype.ext (by
    change edge _ _ (i,Grid.line half 1 1) = R _ _ y
    rw [at1,high];rfl)
  continuous_toFun := ((edge _ _).continuous.comp
    (continuous_const.prodMk (Grid.line half 1).continuous)).subtype_mk _

def cross : Crossing (U (roots x) (roots y)) (V (roots x) (roots y)) :=
  ⟨feet _ _,(leftLeg x y false).trans (leftLeg x y true).symm,
    (rightLeg x y false).trans (rightLeg x y true).symm⟩

def birth [PathConnectedSpace X] : Step X (Plus x) := step (roots x) x
def meridian [PathConnectedSpace X] : Pi1 (incl x x) :=
  (birth x).fresh x (cross x ()) (leftLeg x () false).symm

theorem addFree [PathConnectedSpace X] :
    Birth (induced (incl x) x) (meridian x) ∧
    Determines (induced (incl x) x) (meridian x) :=
  ⟨(birth x).free x (cross x ()) (leftLeg x () false).symm,
   (birth x).determines x (cross x ()) (leftLeg x () false).symm (tip (roots x))⟩

theorem edge_equiv [PathConnectedSpace X] :
    Function.Bijective (substitute (induced (incl x) x) (meridian x)) :=
  free_iso _ _ (addFree x).1 (addFree x).2

abbrev Circle := Plus ()
abbrev basepoint : Circle := (cross () ()).start.val
abbrev around : Path basepoint basepoint := (cross () ()).circuit
instance circle_pc : PathConnectedSpace Circle := whole (roots ())

theorem generates (t : Pi1 basepoint) : ∃ n : ℤ, t = loop around ^ n := by
  letI := cone (left (roots ()) (roots ()) ()) ()
  letI := cone (right (roots ()) (roots ()) ()) ()
  exact (cross () ()).cyclic (cover _ _) t
end BK.Geo.Bridge
