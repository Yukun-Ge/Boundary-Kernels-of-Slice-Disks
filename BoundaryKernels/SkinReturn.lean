import BoundaryKernels.SkinTransport

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

open Split
variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
omit [TopologicalSpace K] [T2Space K] [CompactSpace K] in
def reverse (p : K × I) : K × I := (p.1,σ p.2)
def reflect (f : C(K × I,W)) : C(K × I,W) :=
  ⟨fun p => Round.reflect (f (reverse p)),by unfold reverse;fun_prop⟩
omit [T2Space K] [CompactSpace K] in
lemma reversed (f : C(K × I,W)) (p : K × I) : reflect f (reverse p) = Round.reflect (f p) := by
  change Round.reflect (f (p.1,σ (σ p.2))) = _
  simp
lemma inv_ref (p : W) : Round.reflect (Round.reflect p) = p := by simp [Round.reflect]
omit [T2Space K] [CompactSpace K] in
lemma ref_i {f : C(K × I,W)} (i : Injective f) : Injective (reflect f) := by
  intro p q h
  have e : reverse p = reverse q := i (Round.reflect.injective h)
  simpa [reverse] using congrArg (reverse (K:=K)) e

theorem chain {s : ℝ} {f g : C(K × I,W)} (i : Injective f) (j : Injective g)
    (v : ∀ p, (f p).2 ≤ s) (u : ∀ p, s ≤ (g p).2)
    (l : ∀ p, (f p).2 = s → p.2 = 1) (k : ∀ x, f (x,1) = g (x,0)) :
    ∃ z : C(K × I,W), Injective z ∧ range z = range f ∪ range g ∧
      (∀ x, z (x,0) = f (x,0)) ∧ (∀ x, z (x,1) = g (x,1)) := by
  have eq : ∀ p q, f p = g q ↔ p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
    rintro ⟨x,t⟩ ⟨y,r⟩
    constructor
    · intro e
      have h : t = 1 := l (x,t) (le_antisymm (v _) (e.symm ▸ u (y,r)))
      subst t
      have a := Prod.mk.inj (j ((k x).symm.trans e))
      exact ⟨a.1,rfl,a.2.symm⟩
    change x = y ∧ t = 1 ∧ r = 0 → _
    rintro ⟨rfl,rfl,rfl⟩;exact k x
  obtain ⟨z,a,_,_,c,d,r⟩ := pair i j eq
  exact ⟨z,a,r,c,d⟩

variable {O : Set E} (m : Round.Design O)
def doubled := forward m ∪ Round.reflect '' forward m
def collar (O : Set E) : C(Knot O × I,W) :=
  ⟨fun p => (p.1.val,7+p.2.val),by fun_prop⟩
def added := doubled m ∪ range (collar O)

lemma ends (p : W) (h : p ∈ doubled m) : 0 ≤ p.2 ∧ p.2 ≤ 7 := by
  rcases h with h|⟨q,h,rfl⟩
  · exact ⟨h.1,h.2.1.trans (by norm_num [mid])⟩
  have k : q.2 ≤ 7/2 := h.2.1
  change 0 ≤ 7-q.2 ∧ 7-q.2 ≤ 7
  constructor <;> linarith [h.1]

lemma collar_i : Injective (collar O) := by
  intro p q h
  have a : p.1.val = q.1.val := congrArg (fun z : W => z.1) h
  have b : 7+p.2.val = 7+q.2.val := congrArg (fun z : W => z.2) h
  exact Prod.ext (Subtype.ext a) (Subtype.ext (by linarith))
lemma collar_range (x : E) (t : ℝ) : (x,t) ∈ range (collar O) ↔ 7 ≤ t ∧ t ≤ 8 ∧ x ∉ O := by
  constructor
  · rintro ⟨⟨z,u⟩,g⟩
    have a : z.val = x := congrArg (fun p : W => p.1) g
    have b : 7+u.val = t := congrArg (fun p : W => p.2) g
    subst x
    exact ⟨by linarith [u.2.1],by linarith [u.2.2],z.property⟩
  rintro ⟨a,b,c⟩
  exact ⟨(⟨x,c⟩,⟨t-7,by constructor <;> linarith⟩),Prod.ext rfl (show 7+(t-7) = t by ring)⟩

lemma bounds (p : W) (h : p ∈ added m) : 0 ≤ p.2 ∧ p.2 ≤ 8 ∧ (p.2 = 8 → p.1 ∉ O) := by
  rcases h with h|h
  · obtain ⟨a,b⟩ := ends m p h
    exact ⟨a,by linarith,fun e => by exfalso;linarith⟩
  obtain ⟨l,k,c⟩ := (collar_range p.1 p.2).mp h
  exact ⟨by linarith,k,fun _ => c⟩

lemma ground (x : E) : Round.event m.c m.a x 0 ↔ x ∉ O := by
  have k := Round.original m (Round.column O) x
  change (0 ≤ (0:ℝ) ∧ ¬ (0 ≤ (0:ℝ) ∧
    (if (0:ℝ) ≤ 7 then Round.event m.c m.a x (min 0 (7-0)) else
      if (0:ℝ) ≤ 8 then x ∉ O else (x,(0:ℝ)-8) ∈ (Round.column O).core))) ↔ _ at k
  norm_num at k
  tauto
lemma at_zero (x : E) : (x,0) ∈ doubled m ↔ x ∉ O := by
  constructor
  · rintro (v|⟨p,k,e⟩)
    · exact (ground m x).mp v.2.2
    have a : 7-p.2 = 0 := congrArg (fun z : W => z.2) e
    have u : p.2 ≤ 7/2 := k.2.1
    exfalso;linarith
  exact fun k => .inl ⟨le_rfl,by norm_num [mid],(ground m x).mpr k⟩

lemma double_eq (x : E) (t : ℝ) :
    (x,t) ∈ doubled m ↔ 0 ≤ t ∧ t ≤ 7 ∧ Round.event m.c m.a x (min t (7-t)) := by
  constructor
  · rintro (h|⟨p,h,e⟩)
    · have j : t ≤ 7/2 := h.2.1
      exact ⟨h.1,by linarith,by rw [min_eq_left (by linarith : t ≤ 7-t)];exact h.2.2⟩
    have v : p.1 = x := congrArg (fun z : W => z.1) e
    have k : 7-p.2 = t := congrArg (fun z : W => z.2) e
    have h1 := h.1
    have a : p.2 ≤ 7/2 := h.2.1
    rw [min_eq_right (by linarith : 7-t ≤ t),show 7-t = p.2 by linarith,←v]
    exact ⟨by linarith,by linarith,h.2.2⟩
  rintro ⟨l,r,h⟩
  rcases le_total t (7-t) with q|q
  · rw [min_eq_left q] at h
    exact .inl ⟨l,show t ≤ 7/2 by linarith,h⟩
  rw [min_eq_right q] at h
  exact .inr ⟨(x,7-t),⟨by dsimp;linarith,show 7-t ≤ 7/2 by linarith,h⟩,
    Prod.ext rfl (show 7-(7-t) = t by ring)⟩

end BK.Geo.Skin
