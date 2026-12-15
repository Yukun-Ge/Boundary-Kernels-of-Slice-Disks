import BoundaryKernels.SkinFeet
import BoundaryKernels.SkinBump

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (h : Old O) {a : Cuff.Box (space O)}
namespace Feet
variable (b : Feet a)
def arc : C(J,Knot O) :=
  ⟨fun z => ⟨tip a (-1) z,b.onOld z⟩,
    (a.emb.continuous.comp (show Continuous (fun z : J => point (-1) z.val) by
      unfold point;fun_prop)).subtype_mk _⟩
lemma arc_i : Injective b.arc := by
  intro z y e
  have h : tip a (-1) z = tip a (-1) y := congrArg Subtype.val e
  exact Subtype.ext (congrArg (fun p : E => p.2) (a.emb.injective h))
lemma marked (z : J) : wing a z 1 = panel (leftPoint b.pos b.le z).val := by
  rw [tip₁,b.fresh];norm_num [panel,leftPoint]
include h in
include b in
lemma right_free (z : J) : wing a z 1 ∈ O := by
  rw [b.marked];exact panel_free h _ (unit _).le
include h in
include b in
lemma left_hit (z : J) (t : I) (k : wing a z t ∉ O) : t = 0 := by
  rcases ends_only a z t (fun v => k v.1) with g|g
  · exact g
  subst t
  exact (k (b.right_free h _)).elim

lemma from_chart (x : E) (k : x ∉ space O) (l : x ∈ a.B) :
    ∃ z : J, |z.val| < 1 ∧ (x = wing a z 0 ∨ x = wing a z 1) := by
  rcases l with v|⟨⟨⟨r,s⟩,t⟩,q,rfl⟩
  · exact (k v.1).elim
  rw [a.links] at k
  change ¬((s ≠ 0 ∨ r < -1 ∨ 1 < r) ∨ -1 < r ∧ r < 1) at k
  push_neg at k
  have g : s = 0 := k.1.1
  subst s
  have u : |t| < 1 := abs_lt.mpr q
  let z : J := ⟨t,abs_le.mp u.le⟩
  refine ⟨z,u,?_⟩
  rw [tip₀,tip₁]
  rcases (k.1.2.1).eq_or_lt with j|j
  · subst r; exact .inl rfl
  have w := (k.1.2.2).antisymm (k.2 j)
  subst r;exact .inr rfl

include h in
lemma relative (x : Knot O) : x ∈ OpenArc b.arc ↔ x.val ∈ a.B := by
  constructor
  · rintro ⟨z,k,rfl⟩
    change tip a (-1) z ∈ a.B
    rw [←tip₀]
    exact not_not.mp (fun g => (ne_of_lt k) ((long_edge a _ _).mp g))
  intro u
  obtain ⟨z,l,r|r⟩ := from_chart x.val (old_off x) u
  · rw [tip₀] at r
    exact ⟨z,l,Subtype.ext r.symm⟩
  exact (x.property (r.symm ▸ b.right_free h z)).elim

include h in
lemma foot [CompactSpace (Knot O)] :
    ∃ f : Foot (Knot O), f.e = b.arc ∧ ∀ x, x.val ∉ a.B ↔ f.r x = 1 := by
  have o : IsOpen a.B := a.opened.union (a.emb.isOpenMap _
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
  have e : OpenArc b.arc = Subtype.val ⁻¹' a.B := Set.ext (b.relative h)
  obtain ⟨f,k⟩ := extend b.arc b.arc_i (e.symm ▸ o.preimage continuous_subtype_val)
  refine ⟨f,k,fun x => ?_⟩
  by_cases g : x ∈ range f.e
  · obtain ⟨z,rfl⟩ := g
    rw [f.value,k]
    change tip a (-1) z ∉ a.B ↔ _
    rw [←tip₀,long_edge]
  rw [f.rest x g,eq_self,iff_true,←b.relative h]
  rintro ⟨z,_,rfl⟩
  exact g ⟨z,by rw [k]⟩
end Feet

def saddle : ℝ := 5/2
def startPiece (O : Set E) : C(Knot O × I,W) :=
  ⟨fun p => (p.1.val,saddle*p.2.val),by fun_prop⟩
def ribbon (a : Cuff.Box (space O)) : C(Strip,W) where
  toFun p := (wing a p.1 p.2,saddle)
  continuous_toFun := by
    exact (a.emb.continuous.comp (show Continuous (fun p : Strip =>
      point (2*(p.2:ℝ)-1) p.1.val) by unfold point;fun_prop)).prodMk continuous_const
def last (a : Cuff.Box (space O)) (p : W) := p.2 = saddle ∧ p.1 ∉ a.B
lemma ribbon_last (p : Strip) : last a (ribbon a p) ↔ |p.1.val| = 1 :=
  (and_iff_right rfl).trans (long_edge a _ _)
lemma start_i : Injective (startPiece O) := by
  intro p q h
  have g : p.1.val = q.1.val := congrArg (fun z : W => z.1) h
  have k : 5/2*(p.2:ℝ) = 5/2*(q.2:ℝ) := congrArg (fun z : W => z.2) h
  exact Prod.ext (Subtype.ext g) (Subtype.ext (by linarith))
lemma ribbon_i : Injective (ribbon a) := by
  intro p q h
  exact Prod.ext_iff.mpr (wing_i a (congrArg (fun z : W => z.1) h))

end BK.Geo.Skin
