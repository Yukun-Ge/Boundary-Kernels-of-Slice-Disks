import BoundaryKernels.HalfPath

/-! The upper and lower halves of the chart, with the deleted lines
on the equator omitted. The contraction points strictly into the half. -/
noncomputable section
open Set Filter CategoryTheory
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Split.Ends
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

def s (i : Bool) : ℝ := if i then 1 else -1
lemma ss (i : Bool) : s i * s i = 1 := by cases i <;> norm_num [s]
lemma nz (i : Bool) : s i ≠ 0 := by cases i <;> norm_num [s]
def patch (i : Bool) : Set E :=
  {x | 0 ≤ s i * x.1.2 ∧ (Cuff.miss x ∨ Cuff.Thin x.1.1)}

instance patch_contractible (i : Bool) : ContractibleSpace (patch i) := by
  apply shrink (S:=patch i) ⟨((0,s i),0),by
    exact ⟨by change 0 ≤ s i * s i;rw [ss];exact zero_le_one,Or.inr Cuff.inside⟩⟩
  intro p t
  by_cases e : (t:ℝ) = 1
  · rw [show t = 1 from Subtype.ext e,segment1]
    exact p.property
  have b : 0 < s i * lerp t (s i) p.val.1.2 := by
    rw [lerp,mul_add,mul_left_comm (s i) (1-(t:ℝ)),ss,mul_one,mul_left_comm (s i) (t:ℝ)]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne t.2.2 e))
      (mul_nonneg t.2.1 p.property.1)
  exact ⟨b.le,.inl (.inl (right_ne_zero_of_mul b.ne'))⟩

variable {Ω : Set E} (a : Cuff.Box Ω) (i : Bool) {x y z : Ω}
def Within (p : Path x y) := ∀ t, ∃ u ∈ patch i, a.q u = (p t).val

lemma concatenate {p : Path x y} {q : Path y z} (hp : Within a i p) (hq : Within a i q) :
    Within a i (p.trans q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

lemma reverse {p : Path x y} (hp : Within a i p) : Within a i p.symm := fun _ => hp _

def project : C(↥(patch i),Ω) :=
  ⟨fun u => ⟨a.q u.val,(a.links _).mpr u.property.2⟩,
    (a.emb.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma project_inj : Function.Injective (project a i) := fun _ _ h =>
  Subtype.ext (a.emb.injective (congrArg Subtype.val h))

theorem unique {p q : Path x y} (hp : Within a i p) (hq : Within a i q) :
    route p = route q := by
  have pull (l : Path x y) (hl : Within a i l) :
      ∃ u : C(I,patch i), ∀ t, project a i (u t) = l t := by
    choose f hf h using hl
    have cf : Continuous f := by
      apply a.emb.isEmbedding.continuous_iff.mpr
      rw [show a.q ∘ f = fun t => (l t).val from funext h]
      exact l.continuous.subtype_val
    exact ⟨⟨_,cf.subtype_mk hf⟩,fun t => Subtype.ext (h t)⟩
  obtain ⟨u,hu⟩ := pull p hp
  obtain ⟨v,hv⟩ := pull q hq
  let U : Path (u 0) (u 1) := ⟨u,rfl,rfl⟩
  let V : Path (u 0) (u 1) := ⟨v,project_inj a i (((hv 0).trans q.source).trans ((hu 0).trans p.source).symm),
    project_inj a i (((hv 1).trans q.target).trans ((hu 1).trans p.target).symm)⟩
  have H := (SimplyConnectedSpace.paths_homotopic U V).map (project a i)
  have e := casting H ((hu 0).trans p.source).symm ((hu 1).trans p.target).symm
  apply Quotient.sound
  change p.Homotopic q
  convert e using 1
  · apply Path.ext;funext t;exact (hu t).symm
  · apply Path.ext;funext t;exact (hv t).symm

end BK.Geo.Split.Ends
