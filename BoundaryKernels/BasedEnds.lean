import BoundaryKernels.HalfPath
import BoundaryKernels.MovieSpace

/-! Express the actual normal relator with the word carried by the strip.
The two end loops are specified by the actual box, with the old whisker
and the fixed rail. They are not postulated to be the input generators. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable (a : Cuff.Box (space O))

open CategoryTheory
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
variable (A : Path (o h j) (far j)) (γ : Path (Fusion.start j) (Fusion.stop j))
  (l : Path (Fusion.start j) a.centre) (r : Path (Fusion.stop j) a.centre)

def entrance : Path (o h j).val (Fusion.start j) := A.map (inc (U O)).continuous
def Xend := along (route (rail h j)) (along (route r) a.rightLoop)
def Mend := along (route (entrance h j A)) (along (route l) a.leftLoop)
def way : Route (o h j).val a.bottom :=
  route (rail h j) ≫ route r ≫ route a.down.symm
def evaluated {G : Type} [Group G] (x m w : G) : G := x * w * m⁻¹ * w⁻¹

theorem crossing (w : Attach.Pre (Pi1 (o h j))) (hw : bandClass h j A γ = identify h j w)
    (split : Pieces γ l r) :
    (along (way h j a r) a.rel)⁻¹ =
      evaluated (Xend h j a r) (Mend h j a A l) (identify h j w) := by
  have ht := transported (rail h j) (entrance h j A) γ.symm (along (route l) a.leftLoop) _ hw
  have e : route γ.symm ≫ route l = route r := by
    rw [route_symm,split.2.2]
    simp [Groupoid.inv_eq_inv]
  rw [route_trans,along_join,←along_join (route γ.symm),e] at ht
  unfold way evaluated Xend Mend
  rw [along_join,along_join,a.ends,map_mul,map_inv,map_mul,map_inv,ht]
  simp only [mul_inv_rev,inv_inv,mul_assoc]

variable [PathConnectedSpace O]
def readBack := (MulEquiv.ofBijective (identify h j) (free_product h j)).symm

def actual (w : Attach.Pre (Pi1 (o h j))) :=
  evaluated (readBack h j (Xend h j a r)) (readBack h j (Mend h j a A l)) w

theorem equation (w : Attach.Pre (Pi1 (o h j))) (hw : bandClass h j A γ = identify h j w)
    (split : Pieces γ l r) :
    identify h j (actual h j a A l r w) = (along (way h j a r) a.rel)⁻¹ := by
  have back (x : Pi1 (o h j).val) : identify h j (readBack h j x) = x :=
    (MulEquiv.ofBijective (identify h j) (free_product h j)).apply_symm_apply _
  rw [crossing h j a A γ l r w hw split,actual,evaluated,map_mul,map_mul,map_mul,
    map_inv,map_inv,back,back]
  rfl

end BK.Geo.Split
