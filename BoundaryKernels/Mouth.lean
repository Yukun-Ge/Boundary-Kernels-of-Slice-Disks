import BoundaryKernels.Surgery

/-! The contour of the actual deleted strip factors into the two
loops that go around its individual ends. Signs use traversal order. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Cuff
open Grid Arc Split

open CategoryTheory
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X}
namespace Box
variable (a : Box A)
def centre : A := ⟨a.q ((0,0),0),(a.links _).mpr (Or.inr inside)⟩
abbrev link := a.contour.comp insert
abbrev diamond := Normal.diamond 0
abbrev highPt := a.link diamond.finish.val

def vertical (i : Bool) : Path (a.link (Normal.mark 0 i).val) a.centre where
  toFun t := ⟨a.q ((0,Split.lerp t (if i then 1 else -1) 0),0),(a.links _).mpr (Or.inr inside)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply a.emb.continuous.comp
    unfold Split.lerp
    fun_prop
  source' := by
    apply Subtype.ext
    change a.q ((0,Split.lerp 0 (if i then 1 else -1) 0),0) =
      a.q ((inflate 0 (if i then 1 else -1),if i then 1 else -1),0)
    simp [inflate]
  target' := Subtype.ext (by simp [centre])

def down : Path a.bottom a.centre := a.vertical false
def up : Path a.highPt a.centre := a.vertical true
def leftPath : Path a.bottom a.highPt :=
  (diamond.newArc.map (inc _).continuous).map a.link.continuous
def rightPath : Path a.bottom a.highPt :=
  (diamond.oldArc.map (inc _).continuous).map a.link.continuous

def leftLoop : Pi1 a.centre := loop (a.down.symm.trans (a.leftPath.trans a.up))
def rightLoop : Pi1 a.centre := loop (a.down.symm.trans (a.rightPath.trans a.up))

theorem outline : a.rel = loop (a.leftPath.trans a.rightPath.symm) := by
  have e := induced_comp insert a.contour b w
  refine e.symm.trans ?_
  change loop ((diamond.newArc.map (inc _).continuous |>.trans
    (diamond.oldArc.symm.map (inc _).continuous)).map a.link.continuous) = _
  simp only [Path.map_trans,Path.map_symm]
  rfl

theorem ends : along (route a.down.symm) a.rel = a.leftLoop * a.rightLoop⁻¹ := by
  rw [a.outline]
  change route a.down.symm ≫ route (a.leftPath.trans a.rightPath.symm) ≫
    Groupoid.inv (route a.down.symm) =
    route (a.down.symm.trans (a.leftPath.trans a.up)) ≫
    Groupoid.inv (route (a.down.symm.trans (a.rightPath.trans a.up)))
  simp [route_symm,route_trans,Category.assoc,Groupoid.inv_eq_inv]

end Box
end BK.Geo.Cuff
