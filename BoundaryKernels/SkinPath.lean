import BoundaryKernels.SkinSampleDisk

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Example
open Ball
variable {b : Bool}

def pin (b : Bool) (s : ℝ) : H b core :=
  ⟨(((1,s),0),0),⟨le_rfl,fun _ => rfl⟩,fun h => by
    have e := h.2.2
    norm_num [cored] at e⟩

lemma line (p q : H b core) (k : ∀ t, chord p.val q.val t ∉ core) : Joined p q := by
  have h (t : I) : side b (chord p.val q.val t) := by
    have l := sub_nonneg.mpr t.property.2
    exact ⟨add_nonneg (mul_nonneg l p.property.1.1)
      (mul_nonneg t.property.1 q.property.1.1),fun g => by
        simp [chord,p.property.1.2 g,q.property.1.2 g]⟩
  exact ⟨⟨⟨fun t => ⟨_,h t,k t⟩,by unfold chord;fun_prop⟩,
    Subtype.ext (chord0 ..),Subtype.ext (chord1 ..)⟩⟩

lemma detour (p : H b core) {s : ℝ} (k : s ≠ 0) (a : 0 ≤ s*p.val.1.1.2) :
    Joined p (pin b 0) := by
  refine Joined.trans (line p (pin b s) ?_) (line _ _ ?_)
  · intro t f
    by_cases e : t = 0
    · rw [e,chord0] at f;exact p.property.2 f
    have d : 0 < t.val := lt_of_le_of_ne t.property.1 fun w => e (Subtype.ext w.symm)
    have v : (1-t.val)*p.val.1.1.2+t.val*s = 0 := f.2.1
    have u := congrArg (fun z => s*z) v
    dsimp at u
    linarith [mul_pos d (mul_self_pos.mpr k),mul_nonneg (sub_nonneg.mpr t.property.2) a]
  intro t f
  have j := f.2.2
  norm_num [cored,chord,pin] at j

lemma path (b : Bool) : PathConnectedSpace (H b core) := by
  have conn (p : H b core) : Joined p (pin b 0) := by
    rcases le_total 0 p.val.1.1.2 with l|l
    · exact detour p one_ne_zero (by simpa)
    exact detour p (s:=-1) (by norm_num) (by linarith)
  exact ⟨⟨pin b 0⟩,fun p q => (conn p).trans (conn q).symm⟩
lemma pcO : PathConnectedSpace openSet := by
  letI := path true
  let f := (flatRim (O:=openSet) (A:=core) cap.trace).symm
  exact f.surjective.pathConnectedSpace f.continuous
lemma pcD : PathConnectedSpace cap.openPart := by
  letI := path false
  let f := (flatInside core).symm
  exact f.surjective.pathConnectedSpace f.continuous
end Example

end BK.Geo.Skin
