import BoundaryKernels.Filling

/-! Infinite families and the perfect-commutator case. -/
noncomputable section
namespace BK.Prescribe
open Function Subgroup Derived
attribute [local instance] derivedSeries_normal
variable {B G H S : Type} [Group B] [Group G] [Group H] [Group S]

def Stationary (G : Type) [Group G] : Prop := derivedSeries G 1 = derivedSeries G 2

theorem fixed (h : Stationary G) {d : ℕ} (hd : 1 ≤ d) :
    derivedSeries G d = derivedSeries G 1 := by
  induction hd with
  | refl => rfl
  | step _ ih => rw [derivedSeries_succ,ih]; exact h.symm

theorem stationary_of_onto (h : Stationary G) (f : G →* H)
    (hf : Surjective (induce 2 f)) : Stationary H := by
  have e : derivedSeries (DQ 2 G) 1 = ⊥ := by
    rw [← map_derivedSeries_eq (onto 2 G) 1,h, map_derivedSeries_eq (onto 2 G), length]
  have b : derivedSeries (DQ 2 H) 1 = ⊥ := by
    rw [← map_derivedSeries_eq hf 1,e,Subgroup.map_bot]
  rw [← map_derivedSeries_eq (onto 2 H) 1,Subgroup.map_eq_bot_iff] at b
  change derivedSeries H 1 ≤ (QuotientGroup.mk' (derivedSeries H 2)).ker at b
  rw [QuotientGroup.ker_mk'] at b
  exact le_antisymm b (lower (by decide))

theorem same_class (h : Stationary G) (x y : G) (d : ℕ) (hd : 1 ≤ d) :
    π d G x = π d G y ↔ π 2 G x = π 2 G y := by
  rw [show π d G x = π d G y ↔ x⁻¹*y ∈ derivedSeries G d from QuotientGroup.eq,
    show π 2 G x = π 2 G y ↔ x⁻¹*y ∈ derivedSeries G 2 from QuotientGroup.eq,
    fixed h hd,h]

theorem all_depths (h : Stationary G) (f : G →* H) (hf : Bijective (induce 2 f))
    (d : ℕ) (hd : 1 ≤ d) : Bijective (induce d f) := by
  have b := stationary_of_onto h f hf.2
  constructor
  · intro a t
    obtain ⟨x,rfl⟩ := onto d G a
    obtain ⟨y,rfl⟩ := onto d G t
    intro eq
    exact (same_class h x y d hd).mpr (hf.1 ((same_class b (f x) (f y) d hd).mp eq))
  · intro t
    obtain ⟨y,rfl⟩ := onto d H t
    obtain ⟨a,ha⟩ := hf.2 (π 2 H y)
    obtain ⟨x,rfl⟩ := onto 2 G a
    exact ⟨π d G x,(same_class b (f x) y d hd).mpr ha⟩

def epis (G S : Type) [Group G] [Group S] : Set (G →* S) := {q | Surjective q}

theorem selected : Selection (epis G S) :=
  ⟨fun _ h => h,fun _ h e => e.surjective.comp h⟩

abbrev arrow (i : B →* G) (m : G) (w : Word (Co G)) := (attach w m).comp i

structure Member (i : B →* G) (m : G) (d r : ℕ) (w : Word (Co G)) : Prop where
  kernel : (arrow i m w).ker = i.ker
  injective : Injective (attach w m)
  derived : Bijective (induce d (attach w m))
  all_derived : Stationary G → ∀ k : ℕ, 1 ≤ k → Bijective (induce k (attach w m))
  integral : Bijective (Amap (attach w m))
  boundary : ∀ t, Amap (attach w m) (Amap i t) = Amap (arrow i m w) t
  action : ∀ t, Amap (attach w m) (deck m t) = deck (attach w m m) (Amap (attach w m) t)
  least : LeastOrder (arrow i m w) r
  small : ∀ (F : Type) [Group F] [Finite F], Nat.card F < r →
    Bijective (fun p : target w m →* F => p.comp (attach w m))

theorem arbitrarily_large [Group.FG G] (i : B →* G) (hi : Surjective i)
    {m : G} (t : Meridian m) (h : Filling.Unbounded G) (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ∃ r : ℕ, n < r ∧ ∃ w, Member i m d r w := by
  obtain ⟨S,g,f,s,ha,hn,q,hq⟩ := h n
  obtain ⟨w,v⟩ := theorem_5_2 ha i hi t selected d hd
  have e : Deep 2 w := fun _ _ c z hc hz => lower hd (v.deep _ c z hc hz)
  have hb : Bijective (induce 2 (attach w m)) :=
    band_bijective _ _ _ _ e (fun x => x.property)
  exact ⟨Nat.card S,hn,w,v.kernel,v.injection,v.derived,fun hg => all_depths hg _ hb,
    v.alexander,v.boundary,v.action,v.least ⟨q,hq⟩,v.small⟩

/-- Uniform bound and pairwise separation, even under independent
stabilizations and a change of the entire boundary marking. -/
theorem theorem_1_3 [Group.FG G] (i : B →* G) (hi : Surjective i)
    {m : G} (t : Meridian m) (h : Filling.Unbounded G) (d : ℕ) (hd : 2 ≤ d) (b : ℕ) :
    ∃ (r : ℕ → ℕ) (w : ℕ → Word (Co G)),
      StrictMono r ∧ (∀ n, b < r n) ∧ (∀ n, Member i m d (r n) (w n)) ∧
      (∀ n k, n ≠ k → ∀ x y, ¬ StableIso (arrow i m (w n)) (arrow i m (w k)) x y) ∧
      (∀ n (U V : Type) [Group U] [Group V] (f : U →* V), Surjective f →
        ∀ x y, ¬ StableIso (arrow i m (w n)) f x y) := by
  choose next up ww good using arbitrarily_large i hi t h d hd
  let u : ℕ → ℕ := Nat.rec b (fun _ x => next x)
  have inc : StrictMono u := strictMono_nat_of_lt_succ fun n => up (u n)
  let r := fun n => u (n+1)
  let w := fun n => ww (u n)
  have hr : StrictMono r := fun _ _ he => inc (Nat.succ_lt_succ he)
  have mem (n : ℕ) : Member i m d (r n) (w n) := good (u n)
  exact ⟨r,w,hr,fun n => inc (Nat.zero_lt_succ n),mem,fun n k hnk =>
    (mem n).least.separates (mem k).least (fun eh => hnk (hr.injective eh)),
    fun n _ _ _ _ _ hf => (mem n).least.no_onto hf⟩

end BK.Prescribe
