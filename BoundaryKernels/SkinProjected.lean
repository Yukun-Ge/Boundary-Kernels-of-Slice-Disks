import BoundaryKernels.SkinInversion

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
variable {A : Set W} {d : C(Disc,W)}
def Proper (S : Set W) (f : C(Disc,W)) :=
  IsEmbedding f ∧ range f = S ∧ ∀ x, Q (f x) ≤ 1 ∧ (Q (f x) = 1 ↔ ‖x.val‖ = 1)
def charted (δ : ProperDisk A d) : C(Disc,W) where
  toFun x := turn (d x)
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    (cont (above (δ.2.2 x).1)).comp d.continuous.continuousAt

lemma inject {x y : W} (i : x ≠ south) (j : y ≠ south) (e : turn x = turn y) : x = y :=
  (invol i).symm.trans ((congrArg turn e).trans (invol j))

lemma above_disk (δ : ProperDisk A d) : ∀ x ∈ A, 0 ≤ x.2 := by
  rw [←δ.2.1]
  rintro _ ⟨x,rfl⟩
  exact (δ.2.2 x).1
theorem proper (δ : ProperDisk A d) : Proper (turn '' A) (charted δ) := by
  refine ⟨emb (fun x y h => δ.1.injective (inject (above (δ.2.2 x).1)
    (above (δ.2.2 y).1) h)),?_,fun x => ?_⟩
  · change range (turn ∘ d) = _
    rw [range_comp,δ.2.1]
  obtain ⟨u,k⟩ := δ.2.2 x
  have z := bounds (above u)
  exact ⟨z.1.mpr u,z.2.1.trans k⟩
lemma closed_image (δ : ProperDisk A d) : IsClosed (turn '' A) := by
  rw [←(proper δ).2.1]
  exact (isCompact_range (charted δ).continuous).isClosed
lemma misses (δ : ProperDisk A d) : south ∉ turn '' A := by
  rintro ⟨q,h,e⟩
  exact avoids (above (above_disk δ q h)) e

lemma mem (δ : ProperDisk A d) {q : W} (k : q ≠ south) :
    turn q ∈ turn '' A ↔ q ∈ A :=
  ⟨by rintro ⟨y,h,e⟩; rwa [←inject (above (above_disk δ _ h)) k e],
    mem_image_of_mem turn⟩

theorem push (δ : ProperDisk A d) {p : W} (a : p ≠ south) (h : RegularAt A p) :
    RegularAt (turn '' A) (turn p) := by
  obtain ⟨f,s,v,j⟩ := h
  have n := avoids a
  have u := cont n
  have l : ∀ᶠ x in 𝓝 (turn p), x ≠ south := isOpen_ne.mem_nhds n
  have t := u.eventually (by rw [invol a];exact s :
    ∀ᶠ x in 𝓝 (turn (turn p)), ContDiffAt ℝ ∞ f x)
  have b : ∀ᶠ x in 𝓝 (turn p), ContDiffAt ℝ ∞ (f ∘ turn) x := by
    filter_upwards [t,l] with x k m
    exact k.comp _ (smooth m)
  refine ⟨f ∘ turn,b,?_,?_⟩
  · have e : (f ∘ turn) ∘ turn =ᶠ[𝓝 p] f := by
      filter_upwards [isOpen_ne.mem_nhds a] with x w
      simp only [comp_apply,invol w]
    have z := fderiv_comp p (b.self_of_nhds.differentiableAt (by simp))
      ((smooth a).differentiableAt (by simp))
    rw [e.fderiv_eq] at z
    intro y
    obtain ⟨x,rfl⟩ := v y
    rw [z]
    exact ⟨_,rfl⟩
  rw [←invol a] at j
  filter_upwards [u.eventually j,l] with x k m
  have r := mem δ (avoids m)
  rw [invol m] at r
  exact r.trans k

theorem ball_inside (δ : ProperDisk A d) (h : Inside A) :
    ∀ p ∈ turn '' A, Q p < 1 → RegularAt (turn '' A) p := by
  rintro _ ⟨x,hx,rfl⟩ k
  have n := above (above_disk δ _ hx)
  exact push δ n (h _ hx ((bounds n).2.2.mp k))

end Ball

end BK.Geo.Skin
