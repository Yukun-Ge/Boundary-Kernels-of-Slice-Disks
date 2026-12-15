import BoundaryKernels.NewCircle
import BoundaryKernels.MovieCover

/-! The comparison loop is built from the actual strip in the split
complement, with specified basing paths. -/
noncomputable section
open Set Filter
open scoped unitInterval Topology
namespace BK.Geo.Split
open Grid Arc

variable {O : Set E} (h : Old O) {d : ℝ} (j : Fusion.Gap (space O) d)

variable (A : Path (o h j) (far j)) (m : Path (far j) (far j))
    (γ : Path (Fusion.start j) (Fusion.stop j))

def rail : Path (o h j).val (Fusion.stop j) :=
  (leg h j false).map (inc (U O)).continuous

def strand : Path (o h j).val (Fusion.start j) := (rail h j).trans γ.symm
def bandClass : Pi1 (o h j).val :=
  loop ((strand h j γ).trans (A.map (inc (U O)).continuous).symm)
def mu : Pi1 (o h j) := along (route A) (loop m)
def attaching : Path (o h j).val (o h j).val :=
  (newLoop h j).trans (Grid.wrap (strand h j γ) (m.map (inc (U O)).continuous)).symm

open Monoid.Coprod in
def wordRel {G : Type} [Group G] (g : G) (w : Attach.Pre G) :=
  Attach.fresh * w * (inl g)⁻¹ * w⁻¹

theorem pick (w : Attach.Pre (Pi1 (o h j))) :
    ∃ p, Fusion.Attached j p ∧ bandClass h j A p = identify h j w := by
  obtain ⟨q,hq⟩ := prescribe (rail h j) (A.map (inc (U O)).continuous) (identify h j w)
  obtain ⟨p,he,hg⟩ := Fusion.realize (straight h) j q.symm
  have e : route p.symm = route q := by
    rw [route_symm,←show route q.symm = route p from Quotient.sound he,route_symm]
    simp
  refine ⟨p,hg,Eq.trans ?_ hq⟩
  unfold bandClass strand loop
  rw [route_trans, route_trans, e]
  rfl

theorem relation (w : Attach.Pre (Pi1 (o h j))) (hw : bandClass h j A γ = identify h j w) :
    loop (attaching h j m γ) = identify h j (wordRel (mu h j A m) w) := by
  have e := transported (rail h j) (A.map (inc (U O)).continuous) γ.symm
    (induced (inc (U O)) (far j) (loop m)) _ hw
  have a : add h j (mu h j A m) = along (route (A.map (inc (U O)).continuous))
      (induced (inc (U O)) (far j) (loop m)) := along_map _ _ _
  erw [← a] at e
  let z : Pi1 (o h j).val := fresh h j
  change z * (along (route ((rail h j).trans γ.symm)) (induced (inc (U O)) (far j) (loop m)))⁻¹ = _
  erw [e,wordRel,map_mul,map_mul,map_mul,map_inv,map_inv]
  have hv : identify h j Attach.fresh = z := fresh_value _ _
  have ha : identify h j (Monoid.Coprod.inl (mu h j A m)) = add h j (mu h j A m) := by
    simp [identify,substitute]
  erw [hv,ha,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [mul_assoc]
end BK.Geo.Split
