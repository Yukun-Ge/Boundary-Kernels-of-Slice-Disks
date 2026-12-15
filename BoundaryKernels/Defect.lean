import BoundaryKernels.Bounded

namespace BK.Height
variable {R A B C X Y : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- The second test uses a preimage *in the boundary image*, even for noninjective i. -/
def Inside (i : B →ₗ[R] A) (n : ℕ) :=
  ∃ q : R, Irreducible q ∧ ∃ b : B, i b ≠ 0 ∧ q • i b = 0 ∧ ∃ a : B, i b = q^n • i a

lemma inside_range (i : B →ₗ[R] A) (n : ℕ) : Inside i n ↔ Reaches i.rangeRestrict n := by
  constructor
  · rintro ⟨q,hq,b,hb,hy,a,ha⟩
    refine ⟨q,hq,b,fun h => hb (congrArg Subtype.val h),Subtype.ext hy,
      i.rangeRestrict a,Subtype.ext ha⟩
  · rintro ⟨q,hq,b,hb,hy,⟨_,a,rfl⟩,ha⟩
    exact ⟨q,hq,b,fun h => hb (Subtype.ext h),congrArg Subtype.val hy,a,
      congrArg Subtype.val ha⟩

lemma outside (i : B →ₗ[R] A) {n} (he : Inside i n) : Reaches i n := by
  obtain ⟨q,hq,b,hb,hy,a,ha⟩ := he
  exact ⟨q,hq,b,hb,hy,i a,ha⟩

structure Levels (i : B →ₗ[R] A) (h l : ℕ) : Prop where
  ambient : Value i h
  inside : ∀ n, 0 < n → (Inside i n ↔ n ≤ l)

lemma Levels.le {i : B →ₗ[R] A} {h l : ℕ} (H : Levels i h l) : l ≤ h := by
  by_cases hl : 0 < l
  · exact (H.ambient l hl).mp (outside i ((H.inside l hl).mpr le_rfl))
  omega

lemma levels [Nontrivial R] [IsBezout R] [WfDvdMonoid R] [Module.Finite R A]
    (i : B →ₗ[R] A) (ht : Module.IsTorsion R A) : ∃ h l, Levels i h l := by
  obtain ⟨h,hh⟩ := height_exists i ht
  have bd : ∃ N, ∀ n, Reaches i.rangeRestrict n → n ≤ N := by
    refine ⟨h,fun n hn => ?_⟩
    by_cases he : 0 < n
    · exact (hh n he).mp (outside i ((inside_range i n).mpr hn))
    omega
  obtain ⟨l,hl⟩ := attained _ bd
  exact ⟨h,l,hh,fun n hn => (inside_range i n).trans (hl n hn)⟩

lemma inside_inj (i : B →ₗ[R] A) (j : A →ₗ[R] X) (hj : Function.Injective j)
    (n : ℕ) : Inside (j.comp i) n ↔ Inside i n := by
  simp only [Inside,ne_eq, LinearMap.comp_apply,← map_smul,←map_zero j,hj.eq_iff]

lemma Levels.stabilize {i : B →ₗ[R] A} {h l : ℕ} (H : Levels i h l)
    (j : A →ₗ[R] X) (r : X →ₗ[R] A) (hr : Function.LeftInverse r j) :
    Levels (j.comp i) h l :=
  ⟨fun n hn => (split i j r hr n).trans (H.ambient n hn),
   fun n hn => (inside_inj i j hr.injective n).trans (H.inside n hn)⟩

lemma Levels.onto {i : B →ₗ[R] A} {h l : ℕ} (H : Levels i h l) (hi : Function.Surjective i) :
    h-l = 0 := by
  by_cases hn : 0 < h
  · obtain ⟨q,hq,b,hb,hy,a,ha⟩ := (H.ambient h hn).mpr le_rfl
    obtain ⟨a,rfl⟩ := hi a
    exact Nat.sub_eq_zero_of_le ((H.inside h hn).mp ⟨q,hq,b,hb,hy,a,ha⟩)
  omega

lemma Levels.preserve {i : B →ₗ[R] X} {j : C →ₗ[R] Y} {h l : ℕ} (H : Levels i h l)
    (σ : R ≃+* R) (e : X ≃+ Y) (sm : ∀ (a : R) x, e (a • x) = σ a • e x)
    (fw : ∀ b, ∃ c, e (i b) = j c) (bw : ∀ c, ∃ b, e (i b) = j c) :
    Levels j h l := by
  have aux : ∀ (P : X → Prop) (Q : Y → Prop), (∀ x, P x ↔ Q (e x)) →
      ∀ n, (∃ q : R, Irreducible q ∧ ∃ c, j c ≠ 0 ∧ q • j c = 0 ∧
                 ∃ y, Q y ∧ j c = q^n • y) ↔
           (∃ q : R, Irreducible q ∧ ∃ b, i b ≠ 0 ∧ q • i b = 0 ∧
                 ∃ x, P x ∧ i b = q^n • x) := by
    intro P Q pe n
    constructor
    · rintro ⟨q,hq,c,hc,ht,y,hy,he⟩
      obtain ⟨b,hb⟩ := bw c
      obtain ⟨x,rfl⟩ := e.surjective y
      refine ⟨σ.symm q,Irreducible.map σ.symm hq,b,fun h => hc ?_,?_,x,(pe x).mpr hy,?_⟩
      · rw [←hb,h,map_zero]
      · apply e.injective
        rw [sm,σ.apply_symm_apply,hb,ht,map_zero]
      · apply e.injective
        rw [sm,map_pow,σ.apply_symm_apply,hb,he]
    · rintro ⟨q,hq,b,hb,ht,x,hx,he⟩
      obtain ⟨c,hc⟩ := fw b
      refine ⟨σ q,Irreducible.map σ hq,c,fun h => hb (e.injective ?_),?_,e x,(pe x).mp hx,?_⟩
      · rw [hc,h,map_zero]
      · rw [←hc,←sm,ht,map_zero]
      · rw [←hc,he,sm,map_pow]
  constructor
  · intro n hn
    simpa [Reaches] using (aux (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) n).trans
      (by simpa [Reaches] using H.ambient n hn : _ ↔ n ≤ h)
  · intro n hn
    have mem : ∀ x, (∃ b, i b = x) ↔ (∃ c, j c = e x) := by
      intro x
      constructor
      · rintro ⟨b,rfl⟩
        obtain ⟨c,hc⟩ := fw b
        exact ⟨c,hc.symm⟩
      · rintro ⟨c,hc⟩
        obtain ⟨b,hb⟩ := bw c
        exact ⟨b,e.injective (hb.trans hc)⟩
    rw [←H.inside n hn]
    have collapse : ∀ {V W : Type} (φ : V → W) (P : W → Prop),
        (∃ w, (∃ v, φ v = w) ∧ P w) ↔ ∃ v, P (φ v) := by
      intro V W φ P
      exact ⟨by rintro ⟨_,⟨v,rfl⟩,h⟩; exact ⟨v,h⟩,
        by rintro ⟨v,h⟩; exact ⟨φ v,⟨v,rfl⟩,h⟩⟩
    simpa only [Inside,collapse] using
      aux (fun x => ∃ b, i b = x) (fun y => ∃ c, j c = y) mem n

lemma Levels.unique {i : B →ₗ[R] A} {h l h' l' : ℕ} (H : Levels i h l)
    (H' : Levels i h' l') : h = h' ∧ l = l' := by
  have eq : ∀ {a b : ℕ}, (∀ n, 0 < n → (n ≤ a ↔ n ≤ b)) → a = b := by
    intro a b f
    have x := f (a+1) (by omega)
    have y := f (b+1) (by omega)
    omega
  exact ⟨eq (fun n hn => (H.ambient n hn).symm.trans (H'.ambient n hn)),
    eq (fun n hn => (H.inside n hn).symm.trans (H'.inside n hn))⟩
end BK.Height
