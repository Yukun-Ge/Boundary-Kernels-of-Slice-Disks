import BoundaryKernels.Choose
import BoundaryKernels.Counting
import BoundaryKernels.Alexander

/-! The algebraic assertions of Theorem 5.2 for the one-relator band group.
The existence of a smooth disk realizing the presentation and the Floer
identity belong to the geometric part of the paper. -/
noncomputable section
namespace BK
open Function Subgroup Interp
attribute [local instance] derivedSeries_normal

variable {B G H F S : Type} [Group B] [Group G] [Group H] [Group F] [Group S]

/-- Least order via a witness and the absence of any smaller witness. -/
def LeastOrder (i : B →* G) (n : ℕ) : Prop :=
  (∃ (T : Type) (_ : Group T) (_ : Finite T), Nat.card T = n ∧ Blocked i T) ∧
  ∀ (T : Type) [Group T] [Finite T], Nat.card T < n → ¬ Blocked i T

theorem boundary_extension (i : B →* G) (hi : Surjective i)
    (j : G →* H) (q : G →* F) : Extends (j.comp i) (q.comp i) ↔ Extends j q :=
  ⟨fun ⟨p,h⟩ => ⟨p,(MonoidHom.cancel_right hi).mp h⟩,
    fun ⟨p,h⟩ => ⟨p,congrArg (fun r : G →* F => r.comp i) h⟩⟩

theorem factor_old (i : B →* G) (hi : Surjective i) (q : B →* F)
    (h : i.ker ≤ q.ker) : ∃ p : G →* F, p.comp i = q :=
  ⟨i.liftOfSurjective hi ⟨q,h⟩,i.liftOfRightInverse_comp _ (rightInverse_surjInv hi) ⟨q,h⟩⟩

theorem no_smaller (i : B →* G) (hi : Surjective i) (j : G →* H)
    (extend : Surjective (fun p : H →* F => p.comp j)) :
    ¬ Blocked (j.comp i) F := by
  rintro ⟨ρ,h,no⟩
  have h' : i.ker ≤ ρ.ker := fun x hx => h (show j (i x) = 1 by
    rw [show i x = 1 from hx,map_one])
  obtain ⟨q,rfl⟩ := factor_old i hi ρ h'
  exact no ((boundary_extension i hi j q).mpr (extend q))

theorem prescribed_count (i : B →* G) (hi : Surjective i) (j : G →* H)
    (hk : (j.comp i).ker = i.ker)
    (E : Set (G →* S)) (ext : ∀ q, Extends (j.comp i) (q.comp i) ↔ q ∉ E) :
    Nonempty (↥E ≃ Failures (j.comp i) S) := by
  classical
  let a : ↥E → Failures (j.comp i) S := fun q =>
    ⟨q.val.comp i,by
      rw [hk]
      intro x hx
      change q.val (i x) = 1
      rw [show i x = 1 from hx,map_one],
      fun h => (ext _).mp h q.property⟩
  refine ⟨Equiv.ofBijective a ⟨?_,?_⟩⟩
  · exact fun _ _ e => Subtype.ext ((MonoidHom.cancel_right hi).mp (congrArg Subtype.val e))
  · rintro ⟨ρ,h,no⟩
    rw [hk] at h
    obtain ⟨q,rfl⟩ := factor_old i hi ρ h
    exact ⟨⟨q,by_contra (fun hn => no ((ext q).mpr hn))⟩,rfl⟩

namespace Prescribe

variable {w : Word (Co G)} {u : P G} {E : Set (G →* S)} {m : G} {a : ℕ}
abbrev target (w : Word (Co G)) (m : G) := Attach.Out w (letters G) m
abbrev attach (w : Word (Co G)) (m : G) := Attach.j w (letters G) m

theorem Values.extend (v : Values E m a u) (e : spells w u) (q : G →* S) :
    Extends (attach w m) q ↔ q ∉ E := by
  change (∃ f : target w m →* S, f.comp (attach w m) = q) ↔ _
  rw [Attach.extends_iff]
  constructor
  · rintro ⟨x,hx⟩ hq
    have hz : ∀ y, y ≠ 1 → ev q y u = 1 := fun y hy =>
      v.neutral _ (Or.inr ⟨q,y,Or.inr hy,rfl⟩)
    exact failure e _ _ hz (v.active _ hq) x hx
  · intro hq
    exact ⟨q m,success e q m (v.neutral _ (Or.inr ⟨q,1,Or.inl hq,rfl⟩))⟩

theorem Values.smaller [Finite F] (v : Values E m a u) (e : spells w u)
    (lt : Nat.card F < Nat.card S) :
    Bijective (fun p : target w m →* F => p.comp (attach w m)) := by
  have z (q : G →* F) (y : F) : ev q y u = 1 :=
    v.neutral _ (Or.inl ⟨F,inferInstance,inferInstance,lt,q,y,rfl⟩)
  have fixed (p : target w m →* F) :
      p (Attach.x w (letters G) m) = p (attach w m m) := by
    have h := congrArg p (Attach.equation w (letters G) m)
    rw [map_rel,map_one] at h
    exact forces e (p.comp (attach w m)) m (fun y _ => z _ y) h
  constructor
  · intro p r he
    apply Attach.agree _ _ _ he
    rw [fixed p,fixed r]
    exact DFunLike.congr_fun (show p.comp (attach w m) = r.comp (attach w m) from he) m
  · intro q
    exact (Attach.extends_iff _ _ _ q).mpr ⟨q m,success e q m (z _ _)⟩

structure Outcome (i : B →* G) (m : G) (E : Set (G →* S)) (d : ℕ)
    (w : Word (Co G)) : Prop where
  deep : Deep d w
  injection : Injective (attach w m)
  kernel : ((attach w m).comp i).ker = i.ker
  derived : Bijective (Derived.induce d (attach w m))
  alexander : Bijective (Amap (attach w m))
  boundary : ∀ t, Amap (attach w m) (Amap i t) = Amap ((attach w m).comp i) t
  action : ∀ t, Amap (attach w m) (deck m t) = deck (attach w m m) (Amap (attach w m) t)
  prescribed : ∀ q : G →* S, Extends ((attach w m).comp i) (q.comp i) ↔ q ∉ E
  small : ∀ (F : Type) [Group F] [Finite F], Nat.card F < Nat.card S →
    Bijective (fun p : target w m →* F => p.comp (attach w m))
  count : defect ((attach w m).comp i) S = Nat.card ↥E
  least : E.Nonempty → LeastOrder ((attach w m).comp i) (Nat.card S)

theorem lower {K : Type} [Group K] {j k : ℕ} (le : j ≤ k) :
    derivedSeries K k ≤ derivedSeries K j := by
  induction le with
  | refl => exact le_rfl
  | step _ ih =>
    rw [derivedSeries_succ]
    exact (commutator_le_inf _ _).trans (inf_le_left.trans ih)

theorem Outcome.of_values [Finite S] (i : B →* G) (hi : Surjective i) (t : Meridian m)
    (v : Values E m a u) (e : spells w u) (ha : 1 ≤ a) : Outcome i m E (a+1) w := by
  have hk := Attach.kernel w (letters G) m t.wind t.unit t.zero i
  have hd := e.deep v.depth
  have two : Deep 2 w := fun K _ c z hc hz =>
    lower (show 2 ≤ a+1 by omega) (hd K c z hc hz)
  have ex (q : G →* S) : Extends ((attach w m).comp i) (q.comp i) ↔ q ∉ E :=
    (boundary_extension i hi _ q).trans (v.extend e q)
  obtain ⟨b⟩ := prescribed_count i hi _ hk E ex
  refine ⟨hd,Attach.injective _ _ _ t.wind t.unit t.zero,hk,
    Derived.band_bijective _ _ _ _ hd (fun x => x.property),
    Amap_bijective _ (Derived.band_bijective _ _ _ _ two (fun x => x.property)),?_,
    Amap_deck _ _,ex,fun _ _ _ lt => v.smaller e lt,Nat.card_congr b.symm,?_⟩
  · intro x
    apply Subtype.ext
    have h : (Derived.induce 2 (attach w m)).comp (Derived.induce 2 i) =
        Derived.induce 2 ((attach w m).comp i) := by
      apply (MonoidHom.cancel_right (Derived.onto 2 B)).mp
      rfl
    exact DFunLike.congr_fun h x.val
  · rintro ⟨q,hq⟩
    let fail := b ⟨q,hq⟩
    exact ⟨⟨S,inferInstance,inferInstance,rfl,fail.val,fail.property⟩,
      fun _ _ _ lt => no_smaller i hi _ (v.smaller e lt).2⟩

/-- Theorem 5.2, group and boundary-map assertions. -/
theorem theorem_5_2 [IsSimpleGroup S] [Finite S] [Group.FG G]
    (ha : Nonabelian S) (i : B →* G) (hi : Surjective i) (t : Meridian m)
    (sel : Selection E) (d : ℕ) (hd : 2 ≤ d) :
    ∃ w, Outcome i m E d w := by
  obtain ⟨u,h⟩ := choose_word ha t sel (d-1)
  obtain ⟨w,hw⟩ := spelling u
  exact ⟨w,by simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using
    Outcome.of_values i hi t h hw (by omega)⟩

end Prescribe
end BK
