import BoundaryKernels.Replacement

/-!
The (2,3) torus gluing, with explicit normalizations of the two generators.
All the input consists of topological spaces, open covers, contractions,
paths and two homotopies of loops. The two winding numbers in the gluing
are recorded by double and triple traversals of actual paths.
-/
noncomputable section
namespace BK.Geo.Grid
variable {X F : Type} [TopologicalSpace X] [Group F]

namespace Belt
variable (s : Belt X)

/-- No relation on the crossing is possible. A representation sending it
to ANY prescribed element is constructed from the two feet. -/
theorem realize (a : F) : ∃ f : Pi1 s.arcs.start.val →* F, f s.arcs.generator = a := by
  letI := s.left
  obtain ⟨f,_,h⟩ := s.arcs.birth s.cover F 1 a
  exact ⟨f,h⟩

theorem at_point (p : X) (d : Path p s.arcs.start.val) (a : F) :
    ∃ f : Pi1 p →* F, f (loop (wrap d s.arcs.circuit)) = a := by
  obtain ⟨f,h⟩ := s.realize a
  refine ⟨f.comp (along (route d)).symm.toMonoidHom,?_⟩
  rw [wrap_loop]
  change f ((along (route d)).symm (along (route d) s.arcs.generator)) = a
  rw [MulEquiv.symm_apply_apply,h]

theorem unique_at {p : X} (d : Path p s.arcs.start.val) (f g : Pi1 p →* F)
    (h : f (loop (wrap d s.arcs.circuit)) = g (loop (wrap d s.arcs.circuit))) : f = g := by
  rw [wrap_loop] at h
  apply MonoidHom.ext
  intro t
  obtain ⟨a,rfl⟩ := (along (route d)).surjective t
  obtain ⟨k,rfl⟩ := s.generated a
  rw [map_zpow,map_zpow,map_zpow]
  exact congrArg (fun z : F => z ^ k) h

/-- Winding is an isomorphism for an overlap with the indicated two-patch geometry. -/
theorem integer : ∃ e : Pi1 s.arcs.start.val ≃* Multiplicative ℤ,
    e s.arcs.generator = Multiplicative.ofAdd (1 : ℤ) := by
  obtain ⟨f,h⟩ := s.realize (Multiplicative.ofAdd (1 : ℤ))
  let g := mer s.arcs.generator
  have fg : Function.RightInverse g f := by
    intro t
    change f (s.arcs.generator ^ t.toAdd) = t
    rw [map_zpow,h]
    apply Multiplicative.toAdd.injective
    simp
  have gf : Function.LeftInverse g f := by
    intro t
    obtain ⟨k,rfl⟩ := s.generated t
    rw [map_zpow,h,map_zpow]
    have h1 : g (Multiplicative.ofAdd (1 : ℤ)) = s.arcs.generator := zpow_one _
    rw [h1]
  exact ⟨MulEquiv.ofBijective f ⟨gf.injective,fg.surjective⟩,h⟩

end Belt

structure Axis (x : X) where
  belt : Belt X
  basing : Path x belt.arcs.start.val

def Axis.turn {x : X} (a : Axis x) : Path x x := wrap a.basing a.belt.arcs.circuit

/-- A certificate for a torus split along a (2,3) curve. This definition
does not assert that a particular knot exterior has such a split. -/
structure Torus23 (X : Type) [TopologicalSpace X] where
  U : Set X
  V : Set X
  cover : OpenPair U V
  rim : Belt (↥(U ∩ V))
  a : Axis (lhs U V rim.arcs.start.val)
  b : Axis (rhs U V rim.arcs.start.val)
  twice : (rim.arcs.circuit.map (lhs U V).continuous).Homotopic (a.turn.trans a.turn)
  thrice : (rim.arcs.circuit.map (rhs U V).continuous).Homotopic
    ((b.turn.trans b.turn).trans b.turn)

namespace Torus23
open Square
variable (t : Torus23 X)
abbrev z := t.rim.arcs.start.val
abbrev x := t.z.val

def A : Pi1 t.x := out t.z (loop t.a.turn)
def B : Pi1 t.x := other t.z (loop t.b.turn)
def m : Pi1 t.x := t.A * t.B⁻¹
def n : Pi1 t.x := t.B⁻¹ * t.A

theorem left_power : seam t.z t.rim.arcs.generator = (loop t.a.turn)^2 := by
  rw [pow_two]
  exact Quotient.sound t.twice

theorem right_power : rightSeam t.z t.rim.arcs.generator = (loop t.b.turn)^3 := by
  rw [pow_succ,pow_two]
  exact Quotient.sound t.thrice

theorem power : t.A^2 = t.B^3 := by
  have h := on_overlap t.z t.rim.arcs.generator
  rw [t.left_power,t.right_power,map_pow,map_pow] at h
  exact h

theorem nm : t.n * t.m = t.B := by
  have h := t.power
  rw [pow_two] at h
  unfold m n
  rw [mul_assoc,← mul_assoc t.A,h]
  group

theorem mnm : t.m * t.n * t.m = t.A := by
  rw [mul_assoc,t.nm,m,inv_mul_cancel_right]

theorem braid : t.m * t.n * t.m = t.n * t.m * t.n := by
  rw [t.mnm,t.nm,n,mul_inv_cancel_left]

def fromT : T →* Pi1 t.x := rep t.m t.n t.braid

theorem unique (f g : Pi1 t.x →* F) (hA : f t.A = g t.A) (hB : f t.B = g t.B) : f = g := by
  letI := t.a.belt.connected
  letI := t.b.belt.connected
  letI := t.rim.connected
  exact unique_gluing t.cover t.z f g
    (t.a.belt.unique_at t.a.basing _ _ hA) (t.b.belt.unique_at t.b.basing _ _ hB)

theorem realize (u v : F) (h : u^2 = v^3) : ∃ f : Pi1 t.x →* F, f t.A = u ∧ f t.B = v := by
  letI := t.a.belt.connected
  letI := t.b.belt.connected
  letI := t.rim.connected
  obtain ⟨f,hf⟩ := t.a.belt.at_point _ t.a.basing u
  obtain ⟨g,hg⟩ := t.b.belt.at_point _ t.b.basing v
  have e (a : Pi1 t.z) : f (seam t.z a) = g (rightSeam t.z a) := by
    obtain ⟨k,rfl⟩ := t.rim.generated a
    simp only [map_zpow,t.left_power,t.right_power,map_pow]
    change (f (loop (wrap t.a.basing t.a.belt.arcs.circuit)) ^ 2) ^ k =
      (g (loop (wrap t.b.basing t.b.belt.arcs.circuit)) ^ 3) ^ k
    rw [hf,hg,h]
  obtain ⟨p,hp,hp'⟩ := gluing t.cover t.z f g e
  exact ⟨p,(DFunLike.congr_fun hp (loop t.a.turn)).trans hf,
    (DFunLike.congr_fun hp' (loop t.b.turn)).trans hg⟩

/-- A marked isomorphism to the two-generator braid presentation. -/
theorem marked : ∃ e : Pi1 t.x ≃* T, e t.m = μ ∧ e t.n = ν := by
  have pow : (μ*ν*μ)^2 = (ν*μ)^3 := by
    rw [pow_two,Square.relation]
    conv_lhs => rhs; rw [← Square.relation]
    simp only [pow_succ,pow_zero,one_mul,mul_assoc]
  obtain ⟨f,hA,hB⟩ := t.realize _ _ pow
  have hm : f t.m = μ := by rw [m,map_mul,map_inv,hA,hB]; group
  have hn : f t.n = ν := by rw [n,map_mul,map_inv,hA,hB,Square.relation]; group
  have e : f.comp t.fromT = MonoidHom.id T := by
    apply PresentedGroup.ext
    intro i
    cases i
    · change f (rep t.m t.n t.braid μ) = μ
      rw [rep_mu,hm]
    · change f (rep t.m t.n t.braid ν) = ν
      rw [rep_nu,hn]
  have d : t.fromT.comp f = MonoidHom.id _ := by
    apply t.unique
    · simp only [MonoidHom.comp_apply,hA,fromT,map_mul,rep_mu,rep_nu,t.mnm,MonoidHom.id_apply]
    · simp only [MonoidHom.comp_apply,hB,fromT,map_mul,rep_mu,rep_nu,t.nm,MonoidHom.id_apply]
  have hf : Function.Bijective f :=
    ⟨Function.LeftInverse.injective (g := t.fromT) (fun a => DFunLike.congr_fun d a),
      fun a => ⟨t.fromT a,DFunLike.congr_fun e a⟩⟩
  exact ⟨MulEquiv.ofBijective f hf,hm,hn⟩

def colour : Colour t.m t.n :=
  trefoil.pull t.marked.choose.toMonoidHom t.m t.n
    t.marked.choose_spec.1 t.marked.choose_spec.2

end Torus23
end BK.Geo.Grid

