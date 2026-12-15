import BoundaryKernels.Three
/-! The cone of a map has a concrete two-patch cover. For a cyclic
attaching space we compute the exact kernel, including a basepoint change. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

theorem joint [PathConnectedSpace X] [PathConnectedSpace Y] (z : K) :
    PathConnectedSpace (J a b) := by
  letI := connected (left a b (a z))
  letI := connected (right a b (b z))
  exact connected_join (cover a b) (midIn a b z)

def endpt (K : Type) [TopologicalSpace K] := ContinuousMap.const K ()
abbrev Cone := J a (endpt K)
abbrev pole := L a (endpt K)

def step [PathConnectedSpace X] (x : X) : Step X (Cone a) :=
  ⟨_,_,cover _ _,connected (left a (endpt K) x),left a (endpt K) x⟩

theorem tip : SimplyConnectedSpace (V a (endpt K)) := cone (right a (endpt K) ()) ()

theorem whole [PathConnectedSpace X] [Nonempty K] : PathConnectedSpace (Cone a) :=
  joint a (endpt K) (Classical.arbitrary K)

theorem meet [PathConnectedSpace K] : PathConnectedSpace (W a b) :=
  connected (mid a b (Classical.arbitrary K))

theorem onto [PathConnectedSpace X] [PathConnectedSpace K] (x : X) :
    Function.Surjective (induced (pole a) x) :=
  (step a x).onto x (tip a) (meet a (endpt K))

theorem generated {z : K} (p : Pi1 z) (cyc : ∀ t : Pi1 z, ∃ n : ℤ, t = p ^ n)
    (t : Pi1 (midIn a b z)) : ∃ n : ℤ, t = induced (midIn a b) z p ^ n := by
  obtain ⟨q,rfl⟩ := ((mid a b z).equiv z).surjective t
  obtain ⟨n,rfl⟩ := cyc q
  exact ⟨n,map_zpow (induced (midIn a b) z) _ _⟩

def slide (s : I) (k : K) : U a b :=
  ⟨edge a b (k,Strip.blend s 0 half),mix_high zero_ne_one half_high s⟩

theorem cylinder {z : K} (p : Path z z) :
    Annular ((p.map a.continuous).map (leftIn a b).continuous)
      ((p.map (midIn a b).continuous).map (lhs _ _).continuous) := by
  refine ⟨⟨fun u => slide a b u.1 (p u.2),?_⟩,?_,?_,?_⟩
  · apply Continuous.subtype_mk
    apply (edge a b).continuous.comp
    apply (p.continuous.comp continuous_snd).prodMk
    unfold Strip.blend
    fun_prop
  · intro t
    apply Subtype.ext
    change edge a b (p t,Strip.blend 0 0 half) = L a b (a (p t))
    rw [Strip.blend0,low]
  · intro t
    apply Subtype.ext
    change edge a b (p t,Strip.blend 1 0 half) = edge a b (p t,half)
    rw [Strip.blend1]
  · intro s
    change slide a b s (p 0) = slide a b s (p 1)
    rw [p.source,p.target]

theorem saddle [PathConnectedSpace X] [PathConnectedSpace K]
    {z : K} (p : Path z z) (cyc : ∀ t : Pi1 z, ∃ n : ℤ, t = loop p ^ n) :
    Saddle (induced (pole a) (a z)) (induced a z (loop p)) := by
  let b := endpt K
  let c := left a b (a z)
  letI := connected c
  letI := tip a
  letI := meet a b
  let v := midIn a b z
  let τ := based (c.core (a z))
  obtain ⟨δ,hδ⟩ := represented (τ (lhs _ _ v))
  have hs : Saddle (out v) (seam v (induced (midIn a b) z (loop p))) :=
    saddle_of_generator (cover a b) v _ (generated a b _ cyc)
  obtain ⟨t,ht⟩ := conjugate (cylinder a b p) τ
  have hl : label τ ((p.map a.continuous).map (leftIn a b).continuous).toContinuousMap =
      induced c.core (a z) (induced a z (loop p)) := label_loop τ (based_at _) _
  have hr : label τ ((p.map (midIn a b).continuous).map (lhs _ _).continuous).toContinuousMap =
      along (route δ) (seam v (induced (midIn a b) z (loop p))) := by
    rw [label_path,hδ];rfl
  rw [hl,hr] at ht
  have e := congrArg (along (route δ)).symm ht
  rw [map_mul,map_mul,MulEquiv.symm_apply_apply] at e
  exact Change.saddle _ _ (c.commute (a z) v δ) (replace_rel hs e)

theorem attach [PathConnectedSpace X] [PathConnectedSpace K] (x : X)
    {z : K} (p : Path z z) (cyc : ∀ t : Pi1 z, ∃ n : ℤ, t = loop p ^ n) :
    Saddle (induced (pole a) x) (label (based x) (a.comp p.toContinuousMap)) := by
  let d := based x (a z)
  have hc (u : Pi1 x) :
      (along (travel (pole a) d)).symm (induced (pole a) x u) =
        induced (pole a) (a z) ((along d).symm u) := by
    apply (along (travel (pole a) d)).injective
    rw [MulEquiv.apply_symm_apply,← along_map,MulEquiv.apply_symm_apply]
  apply Change.saddle _ _ hc
  rw [label_via]
  change Saddle _ ((along d).symm (along d (induced a z (loop p))))
  rw [MulEquiv.symm_apply_apply]
  exact saddle a p cyc
end BK.Geo.Bridge
