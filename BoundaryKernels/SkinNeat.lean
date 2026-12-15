import BoundaryKernels.SkinMaps

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Ball
open Split Round

/-- Local smooth coordinates for the triple (ambient ball, boundary sphere, disk). -/
def NeatAt (S : Set W) (y : W) :=
  ∃ (x : W) (f g : W → W), f x = y ∧ g y = x ∧
    (∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ f p ∧ g (f p) = p ∧
      (Q (f p) ≤ 1 ↔ 0 ≤ p.2) ∧ (Q (f p) = 1 ↔ p.2 = 0) ∧
      (f p ∈ S ↔ 0 ≤ p.2 ∧ p.1.1.2 = 0 ∧ p.1.1.1 = 0)) ∧
    (∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ g p ∧ f (g p) = p)

variable {O : Set E} {c : Cap O} {d : C(Disc,W)}
lemma boundary_chart (a : Ready c d) {u : E} (e : u ∉ O) :
    NeatAt (turn '' c.core) (turn (u,0)) := by
  obtain ⟨δ,s,⟨ε,l,t⟩,_⟩ := a
  obtain ⟨q,r,j,rfl,k⟩ := s u e
  let f := Prod.map q (id : ℝ → ℝ)
  let g := Prod.map (invFun q) (id : ℝ → ℝ)
  let x : W := (r,0)
  have m : IsOpenEmbedding f := j.1.prodMap (Homeomorph.refl ℝ).isOpenEmbedding
  have v : LeftInverse g f := fun _ => Prod.ext (leftInverse_invFun j.1.injective _) rfl
  have n : f x ≠ south := above le_rfl
  have z : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g (f p) := by
    filter_upwards [(show ContinuousAt Prod.fst x from continuousAt_fst).eventually j.2] with p h
    exact ⟨(h.1.comp p contDiffAt_fst).prodMk contDiffAt_snd,
      (h.2.comp (f p) contDiffAt_fst).prodMk contDiffAt_snd⟩
  have y : ∀ᶠ p in 𝓝 (f x), ContDiffAt ℝ ∞ g p ∧ f (g p) = p := by
    rw [←m.map_nhds_eq,eventually_map]
    filter_upwards [z] with p h
    exact ⟨h.2,by rw [v p]⟩
  refine ⟨x,turn ∘ f,g ∘ turn,rfl,?_,?_,?_⟩
  · change g (turn (turn (f x))) = x
    rw [invol n,v x]
  · have ne := m.continuous.continuousAt.eventually (isOpen_ne.mem_nhds n)
    have ct : ContinuousAt Prod.snd x := continuousAt_snd
    filter_upwards [ne,z,continuousAt_fst.eventually k,ct.eventually (gt_mem_nhds l)]
      with p w j' b a'
    refine ⟨(smooth w).comp _ j'.1,?_,(bounds w).1,(bounds w).2.1,?_⟩
    · simp only [comp_apply,invol w,v p]
    rw [comp_apply,mem δ w]
    constructor
    · intro r'
      have h : 0 ≤ p.2 := above_disk δ (f p) r'
      exact ⟨h,b.mp (fun o => (t _ p.2 h (le_of_lt a')).mpr o r')⟩
    rintro ⟨h,u'⟩
    exact not_not.mp fun r' => (b.mpr u') ((t _ p.2 h (le_of_lt a')).mp r')
  have y' : ∀ᶠ p in 𝓝 (turn (turn (f x))), ContDiffAt ℝ ∞ g p ∧ f (g p) = p := by
    rw [invol n];exact y
  filter_upwards [(cont (avoids n)).eventually y',isOpen_ne.mem_nhds (avoids n)] with p k' n'
  exact ⟨k'.1.comp _ (smooth n'),by simp only [comp_apply,k'.2,invol n']⟩

theorem neat (a : Ready c d) (y : W) (w : y ∈ turn '' c.core) (k : Q y = 1) :
    NeatAt (turn '' c.core) y := by
  obtain ⟨⟨u,t⟩,e,rfl⟩ := w
  have z : t = 0 := (bounds (above (above_disk a.1 _ e))).2.1.mp k
  subst t
  exact boundary_chart a (fun g => (c.trace _).mpr g e)
end Ball

end BK.Geo.Skin
