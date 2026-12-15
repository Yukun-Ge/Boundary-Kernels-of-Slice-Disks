import BoundaryKernels.Witness
import BoundaryKernels.Paths

/-!
The two elementary handle inputs are separated from the deduction.
We only use that representations extend over the birth with arbitrary value
on the fresh generator, and that the saddle kills exactly the indicated
normal closure. These statements are hypotheses on the handle maps.
-/
noncomputable section
namespace BK.Geo
open Square
variable {B P R G H F : Type} [Group B] [Group P] [Group R] [Group G] [Group H] [Group F]

def word (m n x : P) : P := band linear (letters m n) m x
def relation (m n x : P) : P := rel linear (letters m n) m x

theorem word_formula (m n x : P) :
    word m n x = m * (x * m⁻¹) * m⁻¹ * (n * m⁻¹) := by
  simp only [word, band, linear, Word.eval, tr, zero_add, pow_one, letters, pair]

theorem relation_map (f : P →* F) (m n x : P) :
    f (relation m n x) = relation (f m) (f n) (f x) := by
  rw [relation, map_rel, map_letters]; rfl

theorem relation_iff (m n x : P) :
    relation m n x = 1 ↔ x = word m n x * m * (word m n x)⁻¹ :=
  rel_iff _ _ _ _

/-- The boundary of a saddle relation, expressed by paths on the split level.
Here c and d are the positive meridians at the ends of the band. -/
theorem parallel {U : Type} [TopologicalSpace U] {o y z : U}
    (a : Path o y) (b : Path o z) (γ : Path y z) (c : Pi1 y) (d : Pi1 z) (n : Pi1 o)
    (hw : loop ((a.trans γ).trans b.symm) = word (along (route b) d) n (along (route a) c)) :
    relation (along (route b) d) n (along (route a) c) =
      along (route a) c * (along (route (a.trans γ)) d)⁻¹ := by
  rw [transported a b γ d _ hw]
  unfold relation rel word
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- Sliding the parallel by powers at the ends conjugates the attaching loop. -/
theorem parallel_powers (x m w : G) (a b : ℤ) :
    x * (x ^ a * w * m ^ b) * m⁻¹ * (x ^ a * w * m ^ b)⁻¹ =
      x ^ a * (x * w * m⁻¹ * w⁻¹) * (x ^ a)⁻¹ := by
  have hx : x * x ^ a = x ^ a * x := (Commute.refl x).zpow_right a
  have hm : m ^ b * m⁻¹ = m⁻¹ * m ^ b := ((Commute.refl m).zpow_left b).inv_right
  rw [mul_inv_rev, mul_inv_rev, ← mul_assoc x (x ^ a * w), ← mul_assoc x (x ^ a), hx]
  simp only [mul_assoc]
  rw [← mul_assoc (m ^ b) m⁻¹, hm]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The representation extension part of a free birth. -/
def Birth (u : B →* P) (x : P) : Prop :=
  ∀ (T : Type) [Group T] (f : B →* T) (t : T), ∃ g : P →* T, g.comp u = f ∧ g x = t

/-- The saddle imposes one normal relation, with no extra generators. -/
def Saddle (v : P →* R) (r : P) : Prop :=
  Function.Surjective v ∧ v.ker = Subgroup.normalClosure {r}

theorem kill {v : P →* R} {r : P} (hv : Saddle v r) : v r = 1 := by
  rw [← MonoidHom.mem_ker, hv.2]
  exact Subgroup.subset_normalClosure (Set.mem_singleton _)

theorem descend {v : P →* R} {r : P} (hv : Saddle v r) (f : P →* F) (h : f r = 1) :
    ∃ g : R →* F, g.comp v = f := by
  have hk : v.ker ≤ f.ker := by
    rw [hv.2]
    apply Subgroup.normalClosure_le_normal
    rintro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    exact h
  let t : { q : P →* F // v.ker ≤ q.ker } := ⟨f,hk⟩
  exact ⟨v.liftOfSurjective hv.1 t,
    v.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hv.1) t⟩

/-- All the data needed of a forward trace for the short proof. -/
structure Trace (k : B →* R) (m n : B) : Prop where
  equation : ∃ x : R, relation (k m) (k n) x = 1
  extend : ∀ (T : Type) [Group T] (f : B →* T) (t : T),
    relation (f m) (f n) t = 1 → ∃ g : R →* T, g.comp k = f

theorem handles {u : B →* P} {v : P →* R} {x : P} {m n : B}
    (hu : Birth u x) (hv : Saddle v (relation (u m) (u n) x)) : Trace (v.comp u) m n := by
  constructor
  · have e := kill hv
    rw [relation_map] at e
    exact ⟨v x,e⟩
  · intro T _ f t ht
    obtain ⟨p,hp,hx⟩ := hu T f t
    have he : p (relation (u m) (u n) x) = 1 := by
      rw [relation_map, hx, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply p, hp, ht]
    obtain ⟨g,hg⟩ := descend hv p he
    refine ⟨g, ?_⟩
    rw [← MonoidHom.comp_assoc, hg, hp]

/-- A colouring and a winding homomorphism suffice. No group presentation
of the boundary or the starting disk is assumed. -/
structure Colour (m n : G) where
  wind : G →* Multiplicative ℤ
  first : wind m = Multiplicative.ofAdd (1:ℤ)
  second : wind n = Multiplicative.ofAdd (1:ℤ)
  paint : G →* S3
  blue : paint m = M3
  red : paint n = N3

def trefoil : Colour μ ν :=
  ⟨exp, exp_m, by simp [exp], rep M3 N3 braid3, rep_mu _ _ _, rep_nu _ _ _⟩

def Colour.pull {m n : G} (c : Colour m n) (f : H →* G) (a b : H)
    (ha : f a = m) (hb : f b = n) : Colour a b where
  wind := c.wind.comp f
  first := by rw [MonoidHom.comp_apply,ha,c.first]
  second := by rw [MonoidHom.comp_apply,hb,c.second]
  paint := c.paint.comp f
  blue := by rw [MonoidHom.comp_apply,ha,c.blue]
  red := by rw [MonoidHom.comp_apply,hb,c.red]


/-- Only the existence part of gluing representations, on one of the pieces.
Uniqueness and generation of the fundamental group of the union are not needed. -/
def CanGlue (k : B →* R) (i : B →* G) (j : G →* H) : Prop :=
  ∀ (T : Type) [Group T] (f : R →* T) (g : G →* T),
    f.comp k = g.comp i → ∃ p : H →* T, p.comp j = g

theorem inject_first {k : B →* R} {i : B →* G} {j : G →* H} {m n : B}
    (t : Trace k m n) (c : Colour (i m) (i n)) (gl : CanGlue k i j) :
    Function.Injective j := by
  have zer : ∀ z, c.wind (letters (i m) (i n) z) = 1 := by
    intro z
    cases z <;> simp only [letters, pair, map_mul, map_inv, c.first, c.second,
      mul_inv_cancel, mul_one]
  obtain ⟨x,hx⟩ := Delay.model_solution linear _ _ c.wind c.first zer
  rw [map_letters] at hx
  obtain ⟨g,hg⟩ := t.extend _ ((Delay.into c.wind).comp i) x hx
  obtain ⟨p,hp⟩ := gl _ g (Delay.into c.wind) hg
  intro a b h
  apply Delay.into_injective c.wind
  rw [← hp]
  exact congrArg p h

/-- Already on the forward trace, the specified three-colouring cannot extend. -/
theorem impossible {k : B →* R} {i : B →* G} {m n : B}
    (t : Trace k m n) (c : Colour (i m) (i n)) : ¬ Extends k (c.paint.comp i) := by
  rintro ⟨p,hp⟩
  obtain ⟨x,hx⟩ := t.equation
  have h := congrArg p hx
  rw [relation_map, map_one, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply p, hp,
    MonoidHom.comp_apply, MonoidHom.comp_apply, c.blue, c.red] at h
  exact no3 (p x) h

/-- The new boundary factors through the reflected trace. Its kernel is read
from the forward copy and nonextension is read from the reverse copy. -/
theorem consequence {D : Type} [Group D]
    {k : B →* R} {i : B →* G} {j : G →* H} {m n : B}
    (t : Trace k m n) (c : Colour (i m) (i n)) (gl : CanGlue k i j)
    (v : R →* D) (u : H →* D) (hu : Function.Injective u)
    (commute : ∀ b, v (k b) = u (j (i b))) :
    (v.comp k).ker = i.ker ∧ Blocked (v.comp k) S3 := by
  have hj := inject_first t c gl
  have hk : (v.comp k).ker = i.ker := by
    ext b
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,commute,
      ← map_one u,hu.eq_iff,← map_one j,hj.eq_iff]
  refine ⟨hk,c.paint.comp i,?_,?_⟩
  · rw [hk]
    intro a ha
    change i a = 1 at ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,ha,map_one]
  · rintro ⟨q,hq⟩
    exact impossible t c ⟨q.comp v,hq⟩

end BK.Geo

