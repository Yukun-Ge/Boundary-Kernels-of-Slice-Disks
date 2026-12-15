import BoundaryKernels.Three

/-! Transport a fundamental group across an honest homotopy. The path at
the basepoint cannot be dropped from a marked van Kampen computation. -/
noncomputable section
open Set
open scoped unitInterval Topology
namespace BK.Geo.Bridge
open Grid
variable {X Y K Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace K] [TopologicalSpace Z] (a : C(K,X)) (b : C(K,Y))

open CategoryTheory

theorem natural [PathConnectedSpace X] (f g : C(K,X)) (H : C(I × K,X))
    (h0 : ∀ k, H (0,k) = f k) (h1 : ∀ k, H (1,k) = g k)
    (z : K) (p : Path (f z) (g z)) (hp : ∀ t, H (t,z) = p t) (u : Pi1 z) :
    along (route p) (induced g z u) = induced f z u := by
  obtain ⟨q,rfl⟩ := loop_rep u
  let τ := based (f z)
  let T : C(I × I,X) := ⟨fun st => H (st.1,q st.2),by fun_prop⟩
  have r₀ : row T 0 = f.comp q.toContinuousMap := ContinuousMap.ext fun _ => h0 _
  have r₁ : row T 1 = g.comp q.toContinuousMap := ContinuousMap.ext fun _ => h1 _
  have c₀ : col T 0 = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro s
    change H (s,q 0) = p s
    rw [q.source,hp]
  have c₁ : col T 1 = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro s
    change H (s,q 1) = p s
    rw [q.target,hp]
  have h := label_flat τ T
  rw [r₀,r₁,c₀,c₁,label_via,label_via,label_path,← close_comp,← close_comp] at h
  have eq : travel f (route q) ≫ route p = route p ≫ travel g (route q) := by
    change τ _ ≫ _ ≫ Groupoid.inv (τ _) = τ _ ≫ _ ≫ Groupoid.inv (τ _) at h
    simpa only [Category.assoc] using (cancel_mono (Groupoid.inv (τ (g z)))).mp
      ((cancel_epi (τ (f z))).mp h)
  change route p ≫ travel g (route q) ≫ Groupoid.inv (route p) = travel f (route q)
  rw [← Category.assoc,← eq,Category.assoc,Groupoid.comp_inv,Category.comp_id]

/-- Transport at a movable centre, on either of the two patches. -/
theorem collar_change {T : Set Y} (c : Collar X T) (x : X) (v : T)
    (δ : Path (c.core x) v) (t : Pi1 x) :
    (along (travel (inc T) (route δ))).symm (induced c.arrow x t) =
      induced (inc T) v ((along (route δ)).symm (c.equiv x t)) := by
  apply (along (travel (inc T) (route δ))).injective
  rw [MulEquiv.apply_symm_apply,←along_map,MulEquiv.apply_symm_apply]
  exact induced_comp _ _ _ _

theorem align [PathConnectedSpace X] {T : Set Y} (c : Collar X T) (v : C(K,T))
    (e : c.ret.comp v = a) (z : K) :
    ∃ (s : Pi1 (a z) ≃* Pi1 (v z)) (d : Pi1 (c.arrow (a z)) ≃* Pi1 ((inc T) (v z))),
      (∀ t, s (induced a z t) = induced v z t) ∧
      ∀ t, d (induced c.arrow (a z) t) = induced (inc T) (v z) (s t) := by
  subst a
  let H : C(I × K,T) := ⟨fun u => c.hom (u.1,v u.2),by fun_prop⟩
  let δ : Path (c.core (c.ret (v z))) (v z) :=
    ⟨⟨fun t => c.hom (t,v z),by fun_prop⟩,c.start _,c.finish _⟩
  letI := connected c
  refine ⟨(c.equiv _).trans (along (route δ)).symm,
    (along (travel (inc T) (route δ))).symm,?_,collar_change c _ _ δ⟩
  intro t
  rw [MulEquiv.trans_apply]
  apply ((along (route δ)).symm_apply_eq).mpr
  have h := natural (c.core.comp (c.ret.comp v)) v H
    (fun _ => c.start _) (fun _ => c.finish _) z δ (fun _ => rfl) t
  exact (h.trans (induced_comp (c.ret.comp v) c.core z t)).symm

end BK.Geo.Bridge
