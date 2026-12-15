import BoundaryKernels.SkinSlits

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Grid

abbrev Middle (b : Bool) (r s : ℝ) := ↥(slit b r s ∩ slit b r (-s))
variable {b : Bool} {r s : ℝ}

lemma between (y : Middle b r s) : away y.val.val := by
  by_contra a
  have m := y.property.1.resolve_left a
  have l := y.property.2.resolve_left a
  linarith

def includeMid (x : W) (h : x ∈ patch b r) (k : away x) : Middle b r s :=
  ⟨⟨x,h,by rintro rfl;norm_num [away] at k⟩,.inl k,.inl k⟩

lemma mid_path (x y : Middle b r s) (a : ∀ t, away (chord x.val.val y.val.val t)) :
    Joined x y := by
  exact ⟨⟨⟨fun t => includeMid _ (in_patch x.val.property.1 y.val.property.1 t) (a t),
    by unfold includeMid chord;fun_prop⟩,
    Subtype.ext (Subtype.ext (chord0 ..)),Subtype.ext (Subtype.ext (chord1 ..))⟩⟩

def axe (e : ℝ) : W := (((e,0),0),0)
def axisPoint (b : Bool) (s : ℝ) {e : ℝ} (a : e ≠ 0) (k : |e| < r) :
    Middle b r s :=
  includeMid (axe e) ⟨⟨le_rfl,fun _ => rfl⟩,by simpa [axe,Prod.norm_def] using k⟩
    (.inl (fun z => a (congrArg Prod.fst z)))

lemma reaches {e : ℝ} (a : e ≠ 0) (k : |e| < r) (y : Middle b r s)
    (l : 0 ≤ e*y.val.val.1.1.1) : Joined (axisPoint b s a k) y := by
  apply mid_path
  intro t
  by_cases u : t = 1
  · rw [u,chord1];exact between y
  have g : 0 < 1-t.val :=
    sub_pos.mpr (lt_of_le_of_ne t.property.2 fun z => u (Subtype.ext z))
  have v := mul_pos g (mul_self_pos.mpr a)
  have j := mul_nonneg t.property.1 l
  left
  intro p
  have q : (1-t.val)*e+t.val*y.val.val.1.1.1 = 0 := congrArg Prod.fst p
  have eq := congrArg (fun w : ℝ => e*w) q
  dsimp at eq
  linarith

lemma mid_pc (b : Bool) (s : ℝ) (h : 0 < r) : PathConnectedSpace (Middle b r s) := by
  have k : 0 < r/2 := half_pos h
  let z : W := (((0,r/2),0),0)
  have a : z ∈ patch b r := by
    refine ⟨⟨le_rfl,fun _ => rfl⟩,?_⟩
    simp [z,Prod.norm_def,abs_of_pos h,h,half_lt_self h]
  let c : Middle b r s := includeMid z a (.inl (fun e => k.ne' (congrArg Prod.snd e)))
  have link (y : Middle b r s) : Joined c y := by
    obtain ⟨e,q,w,v⟩ : ∃ e : ℝ, e ≠ 0 ∧ |e| < r ∧ 0 ≤ e*y.val.val.1.1.1 := by
      rcases le_total 0 y.val.val.1.1.1 with l|l
      · exact ⟨r/2,k.ne',by rw [abs_of_pos k];linarith,mul_nonneg k.le l⟩
      exact ⟨-(r/2),neg_ne_zero.mpr k.ne',by rw [abs_neg,abs_of_pos k];linarith,
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr k.le) l⟩
    have u : 0 ≤ e*c.val.val.1.1.1 := by change 0 ≤ e*0;simp
    exact (reaches q w c u).symm.trans (reaches q w y v)
  exact ⟨⟨c⟩,fun x y => (link x).symm.trans (link y)⟩

lemma punctured (b : Bool) (h : 0 < r) :
    PathConnectedSpace (hole b r) ∧ ∀ x : hole b r, ∀ a : Pi1 x, a = 1 := by
  have k : 0 < r/2 := half_pos h
  letI := mid_pc b (r/2) h
  letI := slit_contract b (r:=r) (s:=r/2) (by rwa [abs_of_pos k]) (by rw [abs_of_pos k];linarith)
  letI := slit_contract b (r:=r) (s:=-(r/2)) (by rwa [abs_neg,abs_of_pos k]) (by rw [abs_neg,abs_of_pos k];linarith)
  let z := Classical.arbitrary (Middle b r (r/2))
  letI := connected_join (slits b r k) z
  have v := (vanKampen (slits b r k) z).1
  refine ⟨inferInstance,fun x a => ?_⟩
  let l := along (based z.val x)
  obtain ⟨u,w⟩ := v (l a)
  have e : u = 1 := @Subsingleton.elim (Path.Homotopic.Quotient _ _) _ _ _
  apply l.injective
  rw [←w,e,map_one,map_one]
end Ball

end BK.Geo.Skin
