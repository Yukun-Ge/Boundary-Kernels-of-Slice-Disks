import BoundaryKernels.Linearize

namespace BK.Aff
open Height
variable {G : Type} [Group G] {R A D : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup D] [Module R D] {m : G} {t : Rˣ}

theorem natural {B : Type} [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] D) (g : B →ₗ[R] A) (ρ : G →* Aff R B) :
    (linear f).comp ((linear g).comp ρ) = (linear (f.comp g)).comp ρ := rfl

theorem base (f : A →ₗ[R] D) (t : Rˣ) :
    linear f (scale t) = scale t := ext (map_zero f) rfl

theorem read (a : A) (t : Rˣ) : (shift a * scale t : Aff R A).v = a :=
  show a + (↑(1:Rˣ):R) • (0:A) = a by simp

/-- Proposition 4.3, module presentation in universal form. The new normalized
representation is constructed from the group presentation, including its action on j.
Uniqueness holds for every coefficient module, with no finiteness assumptions. -/
theorem attach {ρ : G →* Aff R A} (old : Represents m t ρ)
    (b : G) (hb : b ∈ commutator G) (p : R) (k : ℕ) (c : ℕ → ℤ) (r : ℕ) (d : ℤ)
    (hf : 1 - (1-(t:R)) * poly t c r d = p^k) :
    ∃ η : Forward.Out m c r d b →* Aff R (Plus p k ((1-(t:R)) • (ρ b).v)),
      Represents (Forward.j m c r d b m) t η ∧
      η.comp (Forward.j m c r d b) =
        (linear (up p k ((1-(t:R)) • (ρ b).v))).comp ρ ∧
      (η (Forward.newX m c r d b)).v = Z p k ((1-(t:R)) • (ρ b).v) := by
  let y := (1-(t:R)) • (ρ b).v
  let U := up p k y
  let z := Z p k y
  let J := Forward.j m c r d b
  let X := Forward.newX m c r d b
  have he : Forward.relation c r d (linear U (ρ m)) (linear U (ρ b))
      (shift z * scale t) = 1 := by
    rw [old.1,base,on_derived ρ hb]
    change Forward.relation _ _ _ _ (shift (U (ρ b).v)) _ = 1
    rw [relation,hf,← map_smul]
    exact (equation p k y).symm
  obtain ⟨η,hη,hX⟩ := Forward.extend m c r d b ((linear U).comp ρ) _ he
  have hv : (η X).v = z := (congrArg v hX).trans (read z t)
  refine ⟨η,⟨?_,?_⟩,hη,hv⟩
  · change (η.comp J) m = scale t
    rw [show η.comp J = _ from hη,MonoidHom.comp_apply,old.1,base]
  intro D _ _ q hm
  obtain ⟨f,hf',uniq⟩ := old.2 D (q.comp J) hm
  have hw := congrArg q (Forward.constraint m c r d b)
  rw [Forward.map_relation,map_one,hm] at hw
  have hq : q X = shift (q X).v * scale t := normalized hw
  have hy : f y = p^k • (q X).v := by
    have hb' : q (J b) = (shift (f (ρ b).v) : Aff R D) := by
      change (q.comp J) b = _
      rw [←hf',MonoidHom.comp_apply,on_derived ρ hb]
      rfl
    change Forward.relation c r d (scale t) (q (J b)) (q X) = 1 at hw
    rw [hb',hq,relation,hf] at hw
    rw [show y = _ from rfl, map_smul]
    exact hw.symm
  obtain ⟨g,hg,hz⟩ := linear_extend p k y f _ hy
  refine ⟨g,?_,?_⟩
  · apply Forward.agree
    · change (linear g).comp (η.comp J) = q.comp J
      rw [show η.comp J = _ from hη, natural, hg,hf']
    · rw [MonoidHom.comp_apply,hX,map_mul,base]
      change (shift (g z) * scale t : Aff R D) = q X
      rw [show g z = _ from hz]
      exact hq.symm
  · intro g' hg'
    apply linear_agree
    · rw [hg]
      apply uniq
      change (linear g').comp ((linear U).comp ρ) = q.comp J
      rw [←hη]
      exact congrArg (fun φ : Forward.Out m c r d b →* Aff R D => φ.comp J) hg'
    · rw [hz]
      change g' z = _
      rw [←hv]
      exact congrArg (fun φ : Forward.Out m c r d b →* Aff R D => (φ X).v) hg'
end BK.Aff
