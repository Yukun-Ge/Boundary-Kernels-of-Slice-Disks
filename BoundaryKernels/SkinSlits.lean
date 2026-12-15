import BoundaryKernels.SkinCap

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Grid

def chord (x y : W) (t : I) := (1-t.val) • x + t.val • y
@[simp] lemma chord0 (x y : W) : chord x y 0 = x := by simp [chord]
@[simp] lemma chord1 (x y : W) : chord x y 1 = y := by simp [chord]

variable {b : Bool} {r : ℝ}
lemma in_patch {x y : W} (a : x ∈ patch b r) (v : y ∈ patch b r) (t : I) :
    chord x y t ∈ patch b r := by
  have z : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have g := t.property.1
  refine ⟨⟨add_nonneg (mul_nonneg z a.1.1) (mul_nonneg g v.1.1),fun h => ?_⟩,?_⟩
  · simp [chord,a.1.2 h,v.1.2 h]
  have l : x ∈ Metric.ball (0:W) r := by simpa [Metric.mem_ball] using a.2
  have k : y ∈ Metric.ball (0:W) r := by simpa [Metric.mem_ball] using v.2
  simpa only [Metric.mem_ball,dist_zero_right,chord] using
    (convex_ball (0:W) r l k z g (sub_add_cancel 1 t.val))

lemma contract {X : Type} [TopologicalSpace X] (p : X) (f : I × X → X)
    (c : Continuous f) (a : ∀ x, f (0,x) = p) (v : ∀ x, f (1,x) = x) : ContractibleSpace X := by
  let g : ContinuousMap.Homotopy (ContinuousMap.const _ p) (ContinuousMap.id X) :=
    { toFun := f
      continuous_toFun := c
      map_zero_left := a
      map_one_left := v }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨g.symm⟩⟩

lemma patch_contract (b : Bool) (k : 0 < r) : ContractibleSpace (patch b r) := by
  let o : patch b r := ⟨0,⟨le_rfl,fun _ => rfl⟩,by simpa using k⟩
  exact contract o (fun y => ⟨chord o y.2 y.1,in_patch o.property y.2.property y.1⟩)
    (by unfold chord;fun_prop) (fun _ => Subtype.ext (chord0 ..)) (fun _ => Subtype.ext (chord1 ..))

def away (p : W) := p.1.1 ≠ 0 ∨ p.2 ≠ 0
def slit (b : Bool) (r s : ℝ) : Set (hole b r) :=
  {p | away p.val ∨ 0 < s*p.val.1.2}

lemma slit_op (b : Bool) (r s : ℝ) : IsOpen (slit b r s) :=
  ((isOpen_ne_fun continuous_subtype_val.fst.fst continuous_const).union
    (isOpen_ne_fun continuous_subtype_val.snd continuous_const)).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst.snd))
lemma slits (b : Bool) (r : ℝ) {s : ℝ} (hs : 0 < s) : OpenPair (slit b r s) (slit b r (-s)) := by
  refine ⟨slit_op ..,slit_op ..,fun p => ?_⟩
  by_cases k : away p.val
  · exact .inl (.inl k)
  have z : p.val.1.2 ≠ 0 := by
    intro j
    unfold away at k;push_neg at k
    exact p.property.2 (Prod.ext (Prod.ext k.1 j) k.2)
  rcases lt_or_gt_of_ne z with u|u
  · exact .inr (.inr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hs) u))
  exact .inl (.inr (mul_pos hs u))

lemma displace {x y : W} (a : x.1.1 = 0) (v : x.2 = 0) (e : away y)
    {t : I} (t0 : t ≠ 0) : away (chord x y t) := by
  have j : (t:ℝ) ≠ 0 := fun w => t0 (Subtype.ext w)
  rcases e with l|l
  · left
    simpa [chord,a] using smul_ne_zero j l
  right
  simpa [chord,v] using mul_ne_zero j l

def post (s : ℝ) : W := ((0,s),0)
lemma slit_contract (b : Bool) {s : ℝ} (q : 0 < |s|) (l : |s| < r) :
    ContractibleSpace (slit b r s) := by
  have ne := abs_pos.mp q
  have pp : post s ∈ patch b r :=
    ⟨⟨le_rfl,fun _ => rfl⟩,by simpa [post,Prod.norm_def] using l⟩
  have f (x : W) (k : x ∈ patch b r) (e : away x ∨ 0 < s*x.1.2) :
      ∃ y : slit b r s, y.val.val = x := by
    have n : x ≠ 0 := by rintro rfl;norm_num [away] at e
    exact ⟨⟨⟨x,k,n⟩,e⟩,rfl⟩
  have w : 0 < s*(post s).1.2 := mul_self_pos.mpr ne
  have h (x : slit b r s) (t : I) :
      away (chord (post s) x.val.val t) ∨ 0 < s*(chord (post s) x.val.val t).1.2 := by
    by_cases z : t = 0
    · rw [z,chord0];exact .inr w
    rcases x.property with e|e
    · exact .inl (displace rfl rfl e z)
    right
    change 0 < s*((1-t.val)*s+t.val*x.val.val.1.2)
    have b0 := (show (0:ℝ) < t.val from lt_of_le_of_ne t.property.1
      (fun k => z (Subtype.ext k.symm)))
    have c := mul_pos b0 e
    have d := mul_nonneg (sub_nonneg.mpr t.property.2) (mul_self_nonneg s)
    nlinarith
  let p := (f _ pp (.inr w)).choose
  let g (a : I × ↥(slit b r s)) :=
    (f _ (in_patch pp a.2.val.property.1 a.1) (h a.2 a.1)).choose
  have ge (a : I × ↥(slit b r s)) : (g a).val.val = chord (post s) a.2.val.val a.1 :=
    (f _ (in_patch pp a.2.val.property.1 a.1) (h a.2 a.1)).choose_spec
  refine contract p g ?_ (fun x => Subtype.ext (Subtype.ext ?_)) (fun x => Subtype.ext (Subtype.ext ?_))
  · apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun a => (g a).val.val)
    simp only [ge]
    unfold chord; fun_prop
  · rw [ge,chord0];exact (f _ pp (.inr w)).choose_spec.symm
  rw [ge,chord1]

end Ball

end BK.Geo.Skin
