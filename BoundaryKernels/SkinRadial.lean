import BoundaryKernels.SkinGlue

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

instance diskCompact : CompactSpace Disc :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

lemma unit (x : Rim) : ‖x.val‖ = 1 := by
  simp
lemma small (x : Disc) : ‖x.val‖ ≤ 1 := by
  exact (dist_zero_right x.val) ▸ (Metric.mem_closedBall.mp x.property)
lemma edge (x : D) : x ∈ Metric.sphere (0:D) 1 ↔ ‖x‖ = 1 := by
  simp [Metric.mem_sphere]
lemma inside (x : D) : x ∈ Metric.closedBall (0:D) 1 ↔ ‖x‖ ≤ 1 := by
  simp [Metric.mem_closedBall]
lemma square (x : D) : ‖x‖ = max |x.1| |x.2| := by simp [Prod.norm_def]
def bd : C(Rim,Disc) := ⟨fun x => ⟨x.val,(inside _).mpr (unit x).le⟩,by fun_prop⟩
lemma is_bd (x : Disc) (h : ‖x.val‖ = 1) : ∃ p, bd p = x :=
  ⟨⟨x.val,(edge _).mpr h⟩,rfl⟩

def normed (x : D) (h : x ≠ 0) : Rim :=
  ⟨‖x‖⁻¹ • x,(edge _).mpr (by rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr h)])⟩

lemma normed_eq (x : D) (h : x ≠ 0) : ‖x‖ • (normed x h).val = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x
lemma unit_ne (x : Rim) : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit];norm_num)

def radial : C(Rim × I,Disc) where
  toFun p := ⟨(p.2:ℝ) • p.1.val,(inside _).mpr (by
    rw [norm_smul_of_nonneg p.2.2.1,unit,mul_one];exact p.2.2.2)⟩
  continuous_toFun := by fun_prop
lemma radial_norm (p : Rim × I) : ‖(radial p).val‖ = (p.2:ℝ) := by
  change ‖(p.2:ℝ) • p.1.val‖ = _
  rw [norm_smul_of_nonneg p.2.2.1,unit,mul_one]
lemma radial_end (p : Rim) : radial (p,1) = bd p :=
  Subtype.ext (one_smul ℝ p.val)
lemma radial_onto : Surjective radial := by
  intro x
  by_cases h : x.val = 0
  · exact ⟨(⟨(1,0),(edge _).mpr (by norm_num [square])⟩,0),
      Subtype.ext ((zero_smul ℝ ((1,0):D)).trans h.symm)⟩
  exact ⟨(normed x.val h,⟨‖x.val‖,norm_nonneg _,small x⟩),Subtype.ext (normed_eq _ h)⟩
lemma radial_eq (p q : Rim × I) :
    radial p = radial q ↔ p.2 = q.2 ∧ (p.2 = 0 ∨ p.1 = q.1) := by
  constructor
  · intro e
    have a : p.2 = q.2 := Subtype.ext (by rw [←radial_norm p,e,radial_norm])
    refine ⟨a,or_iff_not_imp_left.mpr fun b => ?_⟩
    have k : (p.2:ℝ) • p.1.val = (q.2:ℝ) • q.1.val := congrArg Subtype.val e
    rw [←a] at k
    exact Subtype.ext ((smul_right_inj (show (p.2:ℝ) ≠ 0 from fun j => b (Subtype.ext j))).mp k)
  rintro ⟨e,g|g⟩
  · apply Subtype.ext
    change (p.2:ℝ) • p.1.val = (q.2:ℝ) • q.1.val
    rw [←e,g];simp
  exact congrArg radial (Prod.ext g e)

def halfDisc : C(Disc,Disc) where
  toFun x := ⟨(1/2:ℝ) • x.val,(inside _).mpr (by rw [norm_smul_of_nonneg (by norm_num)];linarith [small x])⟩
  continuous_toFun := by fun_prop
def shell : C(Rim × I,Disc) :=
  ⟨fun p => radial (p.1,⟨(1+(p.2:ℝ))/2,by constructor <;> linarith [p.2.2.1,p.2.2.2]⟩),
    by fun_prop⟩
lemma shell_norm (p : Rim × I) : ‖(shell p).val‖ = (1+(p.2:ℝ))/2 := radial_norm _
lemma half_norm (p : Disc) : ‖(halfDisc p).val‖ = ‖p.val‖/2 := by
  change ‖(1/2:ℝ) • p.val‖ = _
  rw [norm_smul_of_nonneg (by norm_num)];ring
lemma shell_end (x : Rim) : shell (x,1) = bd x := by
  apply Subtype.ext
  change ((1+(1:ℝ))/2) • x.val = x.val
  norm_num
lemma match_shell (x : Rim) : shell (x,0) = halfDisc (bd x) := by
  apply Subtype.ext
  change ((1+(0:ℝ))/2) • x.val = (1/2:ℝ) • x.val
  rw [add_zero]

lemma radial_cover : Covered halfDisc shell := by
  intro x
  rcases le_total (2*‖x.val‖) 1 with e|e
  · exact .inl ⟨⟨(2:ℝ) • x.val,(inside _).mpr (by rw [norm_smul_of_nonneg (by norm_num)];exact e)⟩,
      Subtype.ext (show (1/2:ℝ) • (2:ℝ) • x.val = x.val by rw [smul_smul];norm_num)⟩
  have n : x.val ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let t : I := ⟨2*‖x.val‖-1,by constructor <;> linarith [small x]⟩
  right
  refine ⟨(normed x.val n,t),Subtype.ext ?_⟩
  change ((1+(2*‖x.val‖-1))/2) • (normed x.val n).val = x.val
  rw [show (1+(2*‖x.val‖-1))/2 = ‖x.val‖ by ring,normed_eq]

lemma half_inj : Injective halfDisc := fun _ _ h =>
  Subtype.ext ((smul_right_inj (show (1/2:ℝ) ≠ 0 by norm_num)).mp (congrArg Subtype.val h))
lemma shell_inj : Injective shell := by
  intro p q h
  have hn := congrArg (fun z : Disc => ‖z.val‖) h
  dsimp only at hn
  rw [shell_norm,shell_norm] at hn
  have a : p.2 = q.2 := Subtype.ext (by linarith)
  have k : ((1+(p.2:ℝ))/2) • p.1.val = ((1+(q.2:ℝ))/2) • q.1.val := congrArg Subtype.val h
  rw [←a] at k
  exact Prod.ext (Subtype.ext ((smul_right_inj (show (1+(p.2:ℝ))/2 ≠ 0 by linarith [p.2.2.1])).mp k)) a

theorem diskJoin {B : Type} [TopologicalSpace B] {f : C(Disc,B)} {g : C(Rim × I,B)}
    (i : Injective f) (j : Injective g)
    (e : ∀ p q, f p = g q ↔ p = bd q.1 ∧ q.2 = 0) :
    ∃ u : C(Disc,B), Injective u ∧ range u = range f ∪ range g ∧
      (∀ x, u (bd x) = g (x,1)) := by
  have k : ∀ p q, halfDisc p = shell q ↔ f p = g q := by
    rintro p ⟨x,t⟩
    rw [e]
    constructor
    · intro a
      have r := congrArg (fun z : Disc => ‖z.val‖) a
      dsimp only at r
      rw [half_norm,shell_norm] at r
      have v : t = 0 := Subtype.ext (show (t:ℝ) = 0 by dsimp at r;linarith [small p,t.2.1])
      subst t
      exact ⟨half_inj (a.trans (match_shell x)),rfl⟩
    rintro ⟨rfl,v⟩
    change t = 0 at v
    subst t
    exact (match_shell x).symm
  obtain ⟨u,v,l,r⟩ := glue half_inj shell_inj radial_cover i j k
  exact ⟨u,v,ranges radial_cover l r,fun x => (congrArg u (shell_end x).symm).trans (r (x,1))⟩

end BK.Geo.Skin
