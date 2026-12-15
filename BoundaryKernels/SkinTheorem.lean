import BoundaryKernels.SkinSeal

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


open Grid Split Split.Ends Round Monoid.Coprod
variable {O : Set E}
/-- The hypotheses on a single input disk. -/
def Ready (c : Cap O) (d : C(Disc,W)) :=
  ProperDisk c.core d ∧ SmoothInput O ∧ c.Collared ∧ Inside c.core
/-- All occurrences of m and of the cap in this predicate are shared. -/
def Surface (m : Design O) (c : Cap O) (d : C(Disc,W)) : Prop :=
  annular m d ∧ (∀ p ∈ forward m, 0 < p.2 → p.2 < mid → RegularAt (forward m) p) ∧
  (∀ x t, 3 ≤ t → t ≤ mid → ((x,t) ∈ forward m ↔ saddleSet m.c m.a x 1)) ∧
  (∃ d' : C(Disc,W), ProperDisk (removed m.c m.a c) d' ∧
     ∀ x : Rim, d' (bd x) = d (bd x)) ∧
  Inside (removed m.c m.a c) ∧
  (∀ x t, 0 ≤ t → t ≤ 1/4 → ((x,t) ∈ removed m.c m.a c ↔ x ∉ O))

theorem surface (h : Old O) (m : Design O) (u : Feet m.a)
    (c : Cap O) {d : C(Disc,W)} (a : Ready c d) : Surface m c d := by
  obtain ⟨δ,s,j,f⟩ := a
  refine ⟨annular_proof c m δ h u,front_reg h m s,?_,disk c m δ h u,
    sealed_reg h m c s j f,fun x _ l k => bottom_collar m c x l k⟩
  intro x t l k
  exact ⟨fun z => (roof_eq m x l).mp z.2.2,
    fun z => ⟨by dsimp;linarith,k,(roof_eq m x l).mpr z⟩⟩

variable (h : Old O) [PathConnectedSpace O] {r : ℝ}
    (j : Fusion.Gap (space O) r) (b : Room O r) (A : Path (Split.o h j) (Split.far j))

theorem from_word {m : Design O} {c : Cap O} [PathConnectedSpace c.openPart]
    {w : Attach.Pre (Pi1 (anchorOld h j))} {d : C(Disc,W)}
    (a : Ready c d) (R : Realizes h m c j b A w) : Surface m c d := by
  obtain ⟨γ,_,_,⟨e,_,_⟩,_,_⟩ := R.2.1.1.1.1.1
  obtain ⟨u⟩ := feet h m.a e
  exact surface h m u c a

/-- One design is chosen before the cap. Its disk carries the computed boundary map. -/
theorem half_space :
    ∃ (r : ℝ) (j : Fusion.Gap (space O) r) (b : Room O r)
      (A : Path (Split.o h j) (Split.far j)),
    ∀ w : Attach.Pre (Pi1 (anchorOld h j)), ∃ m : Design O,
    ∀ (c : Cap O) [PathConnectedSpace c.openPart] (d : C(Disc,W)), Ready c d →
      Realizes h m c j b A w ∧ Surface m c d ∧
      (let f := induced c.initial (anchorOld h j)
       let B := cap f w
       let R := Attach.fresh * B * (inl (f (peripheral h j b A)))⁻¹ * B⁻¹
       ∃ Φ : presented R ≃* Pi1 (actual m c (anchorOld h j)),
          ∀ t, Φ (old R (f t)) = induced (actual m c) (anchorOld h j) t) := by
  obtain ⟨r,j,b,A,H⟩ := all_words h
  refine ⟨r,j,b,A,fun w => ?_⟩
  obtain ⟨m,P⟩ := H w
  refine ⟨m,fun c _ d a => ⟨P c,from_word h j b A a (P c),?_⟩⟩
  intro f B R
  have e : cap (boundaryGroup h j c.initial) (wordRel (peripheral h j b A) w) = R := by
    unfold R B wordRel
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,cap,fresh_value]
    rfl
  exact rewrite_same e (P c).2.2

end BK.Geo.Skin
