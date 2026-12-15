import BoundaryKernels.SkinCollar

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {O : Set E} (c : Round.Cap O) (m : Round.Design O)

/-- Only the input disk is assumed. Norms in D and W are product (maximum) norms. -/
def ProperDisk (B : Set W) (d : C(Disc,W)) : Prop :=
  IsEmbedding d ∧ range d = B ∧ ∀ p, 0 ≤ (d p).2 ∧ ((d p).2 = 0 ↔ ‖p.val‖ = 1)

variable {d : C(Disc,W)} (δ : ProperDisk c.core d)
lemma endPoint (δ : ProperDisk c.core d) (x : Rim) : (d (bd x)).2 = 0 :=
  (δ.2.2 _).2.mpr (unit x)
lemma lies (δ : ProperDisk c.core d) (x : Rim) : (d (bd x)).1 ∉ O := by
  intro k
  have v := (c.trace _).mpr k
  rw [←endPoint c δ x,Prod.mk.eta,←δ.2.1] at v
  exact v (mem_range_self _)
def knotMap (δ : ProperDisk c.core d) : C(Rim,Knot O) :=
  ⟨fun x => ⟨_,lies c δ x⟩,(d.continuous.comp bd.continuous).fst.subtype_mk _⟩
include δ in
lemma knot_pt (x : Rim) : d (bd x) = ((knotMap c δ x).val,0) :=
  Prod.ext rfl (endPoint c δ x)
include δ in
theorem knot_bij : Bijective (knotMap c δ) := by
  constructor
  · intro x y e
    have k : d (bd x) = d (bd y) := by rw [knot_pt c δ x,knot_pt c δ y,e]
    exact Subtype.ext (congrArg (fun z : Disc => z.val) (δ.1.injective k))
  intro x
  have j : (x.val,(0:ℝ)) ∈ c.core :=
    not_not.mp fun k => x.property ((c.trace _).mp k)
  rw [←δ.2.1] at j
  obtain ⟨p,f⟩ := j
  have g : (d p).2 = 0 := congrArg Prod.snd f
  obtain ⟨w,rfl⟩ := is_bd p ((δ.2.2 p).2.mp g)
  exact ⟨w,Subtype.ext (congrArg Prod.fst f)⟩

include δ in
theorem knot_homeo : ∃ e : Rim ≃ₜ Knot O, ∀ x, (e x).val = (d (bd x)).1 := by
  let w := Equiv.ofBijective (knotMap c δ) (knot_bij c δ)
  have k : Continuous w := (knotMap c δ).continuous
  exact ⟨k.homeoOfEquivCompactToT2,fun _ => rfl⟩

include δ in
lemma compactOld : CompactSpace (Knot O) :=
  ⟨by
    rw [← (knot_bij c δ).2.range_eq]
    exact isCompact_range (knotMap c δ).continuous⟩

def annular (d : C(Disc,W)) : Prop :=
  ∃ f : C(Rim × I,W), IsEmbedding f ∧ range f = forward m ∧
    (∀ x, f (x,0) = d (bd x)) ∧
    (∀ p, (f p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (f p).2 = mid ↔ p.2 = 1)

variable (h : Old O) (b : Feet m.a)
include h b δ
theorem annular_proof : annular m d := by
  letI := compactOld c δ
  obtain ⟨f,i,r,z,t⟩ := annulus h m b
  let e : C(Rim × I,Knot O × I) := ⟨fun p => (knotMap c δ p.1,p.2),by fun_prop⟩
  have s := knot_bij c δ
  have ei : Injective e := fun _ _ g => Prod.ext (s.1 (congrArg Prod.fst g)) (congrArg (fun z : Knot O × I => z.2) g)
  have es : Surjective e := by
    rintro ⟨x,t⟩
    obtain ⟨u,rfl⟩ := s.2 x
    exact ⟨(u,t),rfl⟩
  have k : range (f.comp e) = forward m := by
    change range (f ∘ e) = _
    rw [range_comp,es.range_eq,image_univ,r]
  have bot (x : Rim) : f (e (x,0)) = d (bd x) := (z _).trans (knot_pt c δ x).symm
  refine ⟨f.comp e,emb (i.comp ei),k,bot,?_,fun p => t (e p)⟩
  rintro ⟨x,v⟩
  change (f (e (x,v))).2 = 0 ↔ v = 0
  constructor
  · intro g
    have w : f (e (x,v)) ∈ forward m := by rw [←r];exact mem_range_self _
    have a := w.2.2
    rw [g,ground] at a
    let y : Knot O := ⟨_,a⟩
    have q := i ((z y).trans (Prod.ext rfl g.symm))
    have q' := congrArg Prod.snd q
    exact q'.symm
  rintro rfl;rw [bot,endPoint c δ]

theorem disk : ∃ d' : C(Disc,W), ProperDisk (Round.removed m.c m.a c) d' ∧
    ∀ x : Rim, d' (bd x) = d (bd x) := by
  letI := compactOld c δ
  obtain ⟨f,i,r,z,t⟩ := full m h b
  let v : C(Rim × I,Knot O × I) := ⟨fun p => (knotMap c δ p.1,σ p.2),by fun_prop⟩
  let g := f.comp v
  let u := (liftCap : C(W,W)).comp d
  have s := knot_bij c δ
  have vi : Injective v := by
    intro p q k
    have e : σ p.2 = σ q.2 := congrArg (fun z : Knot O × I => z.2) k
    exact Prod.ext (s.1 (congrArg Prod.fst k)) (by simpa using congrArg (fun t : I => σ t) e)
  have vs : Surjective v := by
    rintro ⟨x,y⟩
    obtain ⟨l,rfl⟩ := s.2 x
    exact ⟨(l,σ y),Prod.ext rfl (by simp [v])⟩
  have gr : range g = added m := by
    change range (f ∘ v) = _
    rw [range_comp,vs.range_eq,image_univ,r]
  have ur : range u = liftCap '' upperCore c := by
    have a : upperCore c = c.core := by
      ext p
      refine ⟨fun y => y.2,fun y => ⟨?_,y⟩⟩
      rw [←δ.2.1] at y
      obtain ⟨x,rfl⟩ := y
      exact (δ.2.2 x).1
    change range (liftCap ∘ d) = _
    rw [range_comp,δ.2.1,a]
  have ui : Injective u := liftCap.injective.comp δ.1.injective
  have gi : Injective g := i.comp vi
  have touch (x : Rim) : u (bd x) = g (x,0) := by
    change liftCap (d (bd x)) = f (knotMap c δ x,σ (0:I))
    rw [knot_pt c δ,unitInterval.symm_zero,t];simp [liftCap]
  have edgeq (x : Rim) : g (x,1) = d (bd x) := by
    change f (knotMap c δ x,σ (1:I)) = _
    rw [unitInterval.symm_one,z,knot_pt c δ]
  have cross : ∀ p q, u p = g q ↔ p = bd q.1 ∧ q.2 = 0 := by
    intro p q
    constructor
    · intro e
      have l := (bounds m _ (show g q ∈ added m by rw [←gr];exact mem_range_self q)).2.1
      have p0 : (d p).2+8 = (g q).2 := congrArg (fun z : W => z.2) e
      obtain ⟨y,rfl⟩ := is_bd p ((δ.2.2 p).2.mp (by linarith [(δ.2.2 p).1]))
      have w := gi ((touch y).symm.trans e)
      rw [←w];exact ⟨rfl,rfl⟩
    rintro ⟨rfl,k⟩
    exact (touch _).trans (congrArg g (Prod.ext rfl k.symm))
  obtain ⟨d',i',r',l⟩ := diskJoin ui gi cross
  have a : range d' = Round.removed m.c m.a c := by rw [r',ur,gr,union,union_comm]
  have y (x : Rim) := (l x).trans (edgeq x)
  refine ⟨d',⟨emb i',a,fun p => ?_⟩,y⟩
  have k : d' p ∈ Round.removed m.c m.a c := by rw [←a];exact mem_range_self _
  refine ⟨k.1,?_,?_⟩
  · intro j
    have g : ((d' p).1,(0:ℝ)) ∈ Round.removed m.c m.a c := by rw [←j];exact k
    have w : (d' p).1 ∉ O := fun l => (Round.original m c _).mpr l |>.2 g
    obtain ⟨x,e⟩ := s.2 (⟨_,w⟩ : Knot O)
    have u : d' (bd x) = d' p := by rw [y,knot_pt c δ x,e];exact Prod.ext rfl j.symm
    rw [←i' u];exact unit x
  intro j
  obtain ⟨x,rfl⟩ := is_bd p j
  rw [y,endPoint c δ]

end BK.Geo.Skin
