import BoundaryKernels.Sweep

/-! Collars of the two poles and of the middle copy, with explicit retractions. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

theorem connected {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {P : Set T}
    [PathConnectedSpace S] (c : Collar S P) : PathConnectedSpace P := by
  have p (x : P) : Path (c.core (c.ret x)) x :=
    ⟨⟨fun t => c.hom (t,x),by fun_prop⟩,c.start x,c.finish x⟩
  refine ⟨⟨c.core (Classical.arbitrary S)⟩,fun x y =>
    ⟨(p x).symm.trans ((PathConnectedSpace.somePath (c.ret x) (c.ret y)).map
       c.core.continuous |>.trans (p y))⟩⟩

theorem cone {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {P : Set T}
    [Subsingleton S] (c : Collar S P) (x : S) : SimplyConnectedSpace P := by
  have H : ContinuousMap.Homotopy (ContinuousMap.const _ (c.core x)) (ContinuousMap.id P) :=
    { toContinuousMap := c.hom
      map_zero_left := fun z => (c.start z).trans (congrArg c.core (Subsingleton.elim _ _))
      map_one_left := c.finish }
  haveI : ContractibleSpace P := (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨H.symm⟩⟩
  infer_instance

def leftIn : C(X,U a b) :=
  ⟨fun z => ⟨L a b z,zero_ne_one⟩,
    ((L a b).continuous).subtype_mk _⟩

def leftOut (x : X) : C(U a b,X) :=
  ⟨fun z => localFn a b (ContinuousMap.id X) (.const Y x) (a.comp ⟨Prod.fst,continuous_fst⟩) z.val,
    on_open a b (first a b).op (ContinuousMap.id X) (.const Y x) (a.comp ⟨Prod.fst,continuous_fst⟩) (fun _ _ => rfl) (fun _ e => (e rfl).elim)⟩

lemma leftret (x : X) {n : K} {t : I} (h : edge a b (n,t) ∈ U a b) :
    leftOut a b x ⟨edge a b (n,t),h⟩ = a n :=
  edge_value a b (ContinuousMap.id X) (.const Y x) (a.comp ⟨Prod.fst,continuous_fst⟩) (fun _ _ => rfl) (fun _ e => (e rfl).elim) h

def left (x : X) : Collar X (U a b) where
  core := leftIn a b
  ret := leftOut a b x
  retract := fun _ => rfl
  hom := (first a b).sweep
  start := by
    rintro ⟨z,h⟩
    induction z using casesJ a b with
    | h u => exact Subtype.ext (moveL a b 0 0 u)
    | i v => exact (h rfl).elim
    | k n t =>
      rw [leftret]
      apply Subtype.ext
      change move a b 0 (edge a b (n,t)) 0 = _
      rw [(first a b).acts h,Strip.blend0,low]
      rfl
  finish := (first a b).finish
  fixed := fun s z => Subtype.ext (moveL a b 0 s z)

def rightIn : C(Y,V a b) :=
  ⟨fun z => ⟨R a b z,one_ne_zero⟩,
    ((R a b).continuous).subtype_mk _⟩

def rightOut (y : Y) : C(V a b,Y) :=
  ⟨fun z => localFn a b (.const X y) (ContinuousMap.id Y) (b.comp ⟨Prod.fst,continuous_fst⟩) z.val,
    on_open a b (second a b).op (.const X y) (ContinuousMap.id Y) (b.comp ⟨Prod.fst,continuous_fst⟩) (fun _ e => (e rfl).elim) (fun _ _ => rfl)⟩

lemma rightret (y : Y) {n : K} {t : I} (h : edge a b (n,t) ∈ V a b) :
    rightOut a b y ⟨edge a b (n,t),h⟩ = b n :=
  edge_value a b (.const X y) (ContinuousMap.id Y) (b.comp ⟨Prod.fst,continuous_fst⟩) (fun _ e => (e rfl).elim) (fun _ _ => rfl) h

def right (y : Y) : Collar Y (V a b) where
  core := rightIn a b
  ret := rightOut a b y
  retract := fun _ => rfl
  hom := (second a b).sweep
  start := by
    rintro ⟨z,h⟩
    induction z using casesJ a b with
    | h u => exact (h rfl).elim
    | i v => exact Subtype.ext (moveR a b 1 0 v)
    | k n t =>
      rw [rightret]
      apply Subtype.ext
      change move a b 1 (edge a b (n,t)) 0 = _
      rw [(second a b).acts h,Strip.blend0,high]
      rfl
  finish := (second a b).finish
  fixed := fun s z => Subtype.ext (moveR a b 1 s z)

def midIn : C(K,W a b) :=
  ⟨fun z => ⟨edge a b (z,half),⟨half_high, half_low⟩⟩,
    ((edge a b).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

def midOut (k : K) : C(W a b,K) :=
  ⟨fun z => localFn a b (.const X k) (.const Y k) (⟨Prod.fst,continuous_fst⟩) z.val,
    on_open a b (common a b).op (.const X k) (.const Y k) (⟨Prod.fst,continuous_fst⟩) (fun _ e => (e.2 rfl).elim) (fun _ e => (e.1 rfl).elim)⟩

lemma midret (k : K) {n : K} {t : I} (h : edge a b (n,t) ∈ W a b) :
    midOut a b k ⟨edge a b (n,t),h⟩ = n :=
  edge_value a b (.const X k) (.const Y k) (⟨Prod.fst,continuous_fst⟩) (fun _ e => (e.2 rfl).elim) (fun _ e => (e.1 rfl).elim) h

def mid (k : K) : Collar K (W a b) where
  core := midIn a b
  ret := midOut a b k
  retract := fun _ => midret _ _ _ _
  hom := (common a b).sweep
  start := by
    rintro ⟨z,h⟩
    induction z using casesJ a b with
    | h u => exact (h.2 rfl).elim
    | i v => exact (h.1 rfl).elim
    | k n t =>
      rw [midret]
      apply Subtype.ext
      change move a b half (edge a b (n,t)) 0 = _
      rw [(common a b).acts h,Strip.blend0]
      rfl
  finish := (common a b).finish
  fixed := by
    intro s z
    apply Subtype.ext
    change move a b half (edge a b (z,half)) s = edge a b (z,half)
    rw [(common a b).acts (k:=z) (t:=half) ⟨half_high,half_low⟩,Strip.blend_same]

end BK.Geo.Bridge
