import BoundaryKernels.Double

/-! From an extension obstruction to a statement about homeomorphisms of
pairs, including boundary motion. No isotopy extension theorem is required. -/
noncomputable section
namespace BK.Geo
open Square
variable {B Y Z U V W : Type} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]

/-- The two spaces have continuous maps in both directions under B.
The maps need not be inverses, even up to homotopy. -/
def Over (i : C(B,Y)) (k : C(B,Z)) : Prop :=
  ∃ (p : C(Y,Z)) (q : C(Z,Y)), p.comp i = k ∧ q.comp k = i

theorem over_refl (i : C(B,Y)) : Over i i :=
  ⟨ContinuousMap.id _,ContinuousMap.id _,rfl,rfl⟩

theorem over_trans {i : C(B,Y)} {k : C(B,Z)} {l : C(B,U)}
    (h : Over i k) (g : Over k l) : Over i l := by
  obtain ⟨p,q,hp,hq⟩ := h
  obtain ⟨r,s,hr,hs⟩ := g
  refine ⟨r.comp p,q.comp s,?_,?_⟩
  · change r.comp (p.comp i) = l
    rw [hp,hr]
  · change q.comp (s.comp l) = i
    rw [hs,hq]

theorem factors {i : C(B,Y)} {k : C(B,Z)} (p : C(Y,Z)) (h : p.comp i = k) (x : B) :
    ∃ f : Pi1 (i x) →* Pi1 (k x), f.comp (induced i x) = induced k x := by
  subst k
  exact ⟨induced p (i x), MonoidHom.ext fun t => (induced_comp i p x t).symm⟩

theorem restriction {G H T F : Type} [Group G] [Group H] [Group T] [Group F]
    {i : T →* G} {k : T →* H} {f : G →* H} (h : f.comp i = k) (ρ : T →* F) :
    i.ker ≤ k.ker ∧ (Extends k ρ → Extends i ρ) := by
  subst k
  constructor
  · intro t ht
    change i t = 1 at ht
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,ht,map_one]
  · rintro ⟨g,hg⟩
    exact ⟨g.comp f,hg⟩

theorem unchanged {i : C(B,Y)} {k : C(B,Z)} (h : Over i k) (x : B) (F : Type) [Group F] :
    (induced i x).ker = (induced k x).ker ∧
    (Blocked (induced i x) F ↔ Blocked (induced k x) F) := by
  obtain ⟨p,q,hp,hq⟩ := h
  obtain ⟨_,hf⟩ := factors p hp x
  obtain ⟨_,hg⟩ := factors q hq x
  have hk := le_antisymm (restriction hf (induced i x)).1 (restriction hg (induced i x)).1
  refine ⟨hk, ?_⟩
  unfold Blocked
  rw [hk]
  exact exists_congr fun ρ => and_congr_right fun _ =>
    not_congr ⟨(restriction hg ρ).2,(restriction hf ρ).2⟩

namespace Plug
variable (outside : C(B,U)) (join : C(V,U)) (socket : C(V,Y))

abbrev result : C(B, Glue.Space join socket) := (Glue.left join socket).comp outside

/-- A retraction of the plug onto the socket extends over the quotient by the
identity outside. The boundary point may be anywhere in the common exterior. -/
theorem collapse (r : C(Y,V)) (h : r.comp socket = ContinuousMap.id V) :
    Over outside (result outside join socket) := by
  let q := Glue.descend join socket (ContinuousMap.id _) (join.comp r)
    (fun t => congrArg join (DFunLike.congr_fun h t).symm)
  exact ⟨Glue.left _ _,q,rfl,rfl⟩

/-- Change plugs independently. Only a continuous left inverse is needed,
with no comparison of the fundamental groups of the two plugs. -/
theorem replace (socket' : C(V,Z)) (r : C(Y,V)) (s : C(Z,V))
    (hr : r.comp socket = ContinuousMap.id V) (hs : s.comp socket' = ContinuousMap.id V) :
    Over (result outside join socket) (result outside join socket') := by
  obtain ⟨p,q,h,k⟩ := collapse outside join socket r hr
  exact over_trans ⟨q,p,k,h⟩ (collapse outside join socket' s hs)

end Plug

/-- A homeomorphism of arrows induces an isomorphism of fundamental group
arrows. Basepoints need only lie in the same component after boundary motion. -/
theorem moving {i : C(B,Y)} {k : C(U,Z)} (a : B ≃ₜ U) (p : Y ≃ₜ Z)
    (h : (p : C(Y,Z)).comp i = k.comp (a : C(B,U))) (x : B) (y : U) (δ : Path y (a x))
    {F : Type} [Group F] (hi : Blocked (induced i x) F) : Blocked (induced k y) F := by
  obtain ⟨d,hd⟩ := square i (a : C(B,U)) (p : C(Y,Z)) k h x
  let α := MulEquiv.ofBijective _ (homeo_bij a x)
  let β := (MulEquiv.ofBijective _ (homeo_bij p (i x))).trans (along d).symm
  have ht : Blocked (induced k (a x)) F := by
    refine transport α β (fun t => ?_) hi
    exact (along d).symm_apply_eq.mpr (hd t).symm
  exact transport (along (route δ)) (along (travel k (route δ)))
    (fun t => (along_map k (route δ) t).symm) ht

namespace Pair
variable (S D : Set W)

abbrev Outside := ↥Dᶜ
abbrev Rim := ↥(S ∩ Dᶜ)

def boundary : C(Rim S D, Outside D) :=
  ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩

/-- Identify the rim by a homeomorphism. Allow the two comparison maps of
the exteriors to be noninvertible, as for a change of local plug. -/
def Models (i : C(B,Y)) : Prop :=
  ∃ e : B ≃ₜ Rim S D, Over i ((boundary S D).comp (e : C(B,Rim S D)))

def Carries (D' : Set W) (f : W ≃ₜ W) : Prop :=
  (∀ t, t ∈ S ↔ f t ∈ S) ∧ (∀ t, t ∈ D ↔ f t ∈ D')

/-- A moving ambient homeomorphism restricts to the complements. -/
theorem exclude {D' : Set W} {i : C(B,Y)} {k : C(B,Z)} {x : B}
    [PathConnectedSpace B] (hi : Blocked (induced i x) S3) (hk : ¬ Blocked (induced k x) S3)
    (mi : Models S D i) (mk : Models S D' k) :
    ¬ ∃ f : W ≃ₜ W, Carries S D D' f := by
  rintro ⟨f,hS,hD⟩
  obtain ⟨e,he⟩ := mi
  obtain ⟨g,hg⟩ := mk
  let u : Outside D ≃ₜ Outside D' := f.subtype (fun t => not_congr (hD t))
  let r : Rim S D ≃ₜ Rim S D' := f.subtype (fun t => and_congr (hS t) (not_congr (hD t)))
  let a := (e.trans r).trans g.symm
  have hc : (u : C(Outside D, Outside D')).comp
      ((boundary S D).comp (e : C(B,Rim S D))) =
      ((boundary S D').comp (g : C(B,Rim S D'))).comp (a : C(B,B)) := by
    apply ContinuousMap.ext
    intro t
    change (boundary S D') (r (e t)) = (boundary S D') (g (g.symm (r (e t))))
    rw [Homeomorph.apply_symm_apply]
  apply hk
  exact (unchanged hg x S3).2.mpr (moving a u hc x x (PathConnectedSpace.somePath _ _)
    ((unchanged he x S3).2.mp hi))

end Pair
end BK.Geo

