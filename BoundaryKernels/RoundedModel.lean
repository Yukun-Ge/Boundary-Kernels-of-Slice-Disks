import BoundaryKernels.TraceEquation
import BoundaryKernels.SeparatedBand

/-! The free boundary is a literal inclusion into the complement of
the coordinate-defined removed set. A single choice before any cap. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split Split.Ends
variable {O : Set E}
structure Design (O : Set E) where
  a : Cuff.Box (space O)
  c : Size
  w : Width
  quiet : Quiet a c w
  chart : Tubular.SmoothBox a

variable (h : Old O) (m : Design O) (D : Cap O)

abbrev body := outsideSet (removed m.c m.a D)
lemma original (x : E) : (x,0) ∈ body m D ↔ x ∈ O := by
  have n : ¬newCircle m.c x 0 := by
    rintro ⟨_,k⟩
    rw [addTop,flat₀ (show (0:ℝ) ≤ 1/4 by norm_num)] at k
    linarith [ln m.c ((x.1.1-2)^2),ln m.c (x.2^2),sq_nonneg (x.1.1-2),sq_nonneg x.2]
  norm_num [body,outsideSet,removed,event,bornSet,n]
def actual : C(↥O,↥(body m D)) where
  toFun x := ⟨(x.val,0),(original m D _).mpr x.property⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def identification : exterior m.c m.w h m.a D ≃ₜ body m D :=
  Homeomorph.setCongr (exact_complement _ _ _ _ h m.quiet)
theorem pointwise (x : O) :
    identification h m D (inclusion m.c m.w h m.a D x) = actual m D x := rfl

abbrev overall := ((transport m.c m.w h m.a D.initial).trans
  (unfoldCap m.c m.w h m.a D)).trans (identification h m D)
theorem free_pointwise (x : O) : overall h m D (freeMap h m.a D.initial x) = actual m D x := by
  rw [overall,Homeomorph.trans_apply,Homeomorph.trans_apply,visible,exposed_eq,pointwise]
lemma attach_collared (k : D.Collared) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x t, 7 ≤ t → t ≤ 8+ε → ((x,t) ∈ body m D ↔ x ∈ O) := by
  obtain ⟨ε,p,v⟩ := k
  refine ⟨ε,p,fun x t u l => ?_⟩
  change (0 ≤ t ∧ ¬(0 ≤ t ∧ (if t ≤ 7 then event m.c m.a x (min t (7-t))
    else if t ≤ 8 then x ∉ O else (x,t-8) ∈ D.core))) ↔ _
  have n : 0 ≤ t := by linarith
  rw [and_iff_right n,and_iff_right n]
  split_ifs with j q
  · have e : t = 7 := by linarith
    subst t
    have b := original m D x
    norm_num [body,outsideSet,removed] at b
    norm_num
    exact b
  · exact not_not
  exact v x _ (by linarith) (by linarith)

def Charts (O : Set E) (h : Old O) (m : Design O) : Prop :=
  Morse m.c true ∧ Morse m.c false ∧
  (∀ p ∈ Cuff.tile, ∀ᶠ r in 𝓝 p, ∀ t : I,
    (m.a.q r,t) ∈ saddleOpen m.c m.w m.a ↔
      ¬(r.1.2 = 0 ∧ eqn m.c false r.1.1 r.2 t = 0)) ∧
  (SmoothInput O → ∀ x,
    (ProductAt (capOpen m.c m.w h) x ∨ ModelAt (capOpen m.c m.w h) x m.c true home (home.symm x)) ∧
    (ProductAt (saddleOpen m.c m.w m.a) x ∨ StaticAt (saddleOpen m.c m.w m.a) x m.c ∨
      ∃ p ∈ Cuff.tile, ModelAt (saddleOpen m.c m.w m.a) x m.c false m.a.q p))

theorem charts : Charts O h m :=
  ⟨morse _ _,morse _ _,saddle_near _ _ _ m.quiet,fun k x =>
    ⟨birth_atlas _ _ _ k x,band_atlas _ _ h _ k m.quiet m.chart x⟩⟩

variable {d : ℝ} (j : Fusion.Gap (space O) d) (b : Room O d) (A : Path (Split.o h j) (Split.far j))
abbrev boundary := induced (actual m D) (anchorOld h j)
theorem compare_body : Same (freeEnd h j m.a D.initial) (boundary h m D j) := by
  let e := overall h m D
  let x := anchorOld h j
  let z := freeMap h m.a D.initial
  have he : (e : C(closed h m.a D.initial,↥(body m D))).comp z = actual m D :=
    ContinuousMap.ext (free_pointwise h m D)
  let r := jump (congrArg (fun u : C(↥O,↥(body m D)) => u x) he)
  let f := MulEquiv.ofBijective _ (homeo_bij e (z x))
  refine ⟨f.trans (along r).symm,fun t => ?_⟩
  rw [MulEquiv.trans_apply]
  exact (along r).symm_apply_eq.mpr ((induced_comp z (e : C(closed h m.a D.initial,↥(body m D)))
    x t).symm.trans (coincide he x t).symm)

local notation "ι" => boundaryGroup h j D.initial
local notation "μ" => peripheral h j b A

def Realizes [PathConnectedSpace O] [PathConnectedSpace D.openPart] (w : Attach.Pre (Pi1 (anchorOld h j))) : Prop :=
  Charts O h m ∧ GraphModel h j b A D.initial w m.a ∧
  Same ((old (cap ι (wordRel μ w))).comp ι) (boundary h m D j)

variable [PathConnectedSpace O]
theorem choose_design (w : Attach.Pre (Pi1 (anchorOld h j))) :
    ∃ m : Design O, ∀ {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
      (i : C(↥O,Y)), GraphModel h j b A i w m.a ∧
      Same ((old (cap (boundaryGroup h j i) (wordRel μ w))).comp (boundaryGroup h j i))
        (arrow m.c m.w h m.a i j) := by
  obtain ⟨a,c,v,q,g⟩ := separated_word h j b A w
  have s := (g (ContinuousMap.id O)).1.1.1.2.1
  refine ⟨⟨a,c,v,q,s⟩,fun {_} _ _ i => ⟨g i,?_⟩⟩
  exact (g i).1.1.2.chain (compare c v h a i j)

theorem rounded_word (w : Attach.Pre (Pi1 (anchorOld h j))) :
    ∃ m : Design O, ∀ (D : Cap O) [PathConnectedSpace D.openPart], Realizes h m D j b A w := by
  obtain ⟨m,H⟩ := choose_design h j b A w
  refine ⟨m,fun D _ => ⟨charts h m,(H D.initial).1,?_⟩⟩
  exact (H D.initial).1.1.1.2.chain
    ((same_free h j m.a D.initial).chain (compare_body h m D j))

theorem all_words :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d) (A : Path (Split.o h j) (Split.far j)),
      ∀ w : Attach.Pre (Pi1 (anchorOld h j)), ∃ m : Design O, ∀ (D : Cap O)
        [PathConnectedSpace D.openPart], Realizes h m D j b A w := by
  obtain ⟨d,j,b⟩ := room h
  letI := pc h
  exact ⟨d,j,b,PathConnectedSpace.somePath _ _,rounded_word h j b _⟩

end BK.Geo.Round
