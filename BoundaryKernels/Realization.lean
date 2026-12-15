import BoundaryKernels.Coefficients
import BoundaryKernels.Defect
import BoundaryKernels.Half

namespace BK.Aff
open Height Prescribe Polynomial
variable {R V A B G : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup A] [Module R A] [Group B] [Group G] {t : Rˣ} {m : G}
  {ρ : G →* Aff R A} {β : B →* Aff R V}

def glue (m b : G) (f : ℤ[X]) := Forward.j m f.coeff f.natDegree (f.coeff f.natDegree) b

/-- An actual ordered one-relator group and its module, with the marked arrow.
Here y is the old coefficient in the paper, before multiplication by 1-t. -/
def Stage (i : B →* G) (m b : G) (t : Rˣ) (β : B →* Aff R V) (ρ : G →* Aff R A)
    (I : V →ₗ[R] A) (p : ℤ[X]) (l k : ℕ) (f : ℤ[X]) : Prop :=
  let j := glue m b f
  let P := specialize t p
  let y := (1-(t:R)) • (ρ b).v
  let U := up P k y
  1 - p^k = (1-X)*f ∧ f.coeff f.natDegree ≠ 0 ∧
  Function.Injective j ∧ (j.comp i).ker = i.ker ∧ Function.Injective U ∧
  Levels (U.comp I) k l ∧ 0 < k-l ∧
  ∃ η : Forward.Out m f.coeff f.natDegree (f.coeff f.natDegree) b →* Aff R (Plus P k y),
    Represents (j m) t η ∧ η.comp j = (linear U).comp ρ ∧
    η.comp (j.comp i) = (linear (U.comp I)).comp β

/-- Algebraic realization for every k above the initial height. The normalized
integral prime and the boundary representative are made explicit. -/
theorem tower [IsDomain R] [IsBezout R] [WfDvdMonoid R] [Module.Finite R A]
    (M : Meridian m) (hρ : Represents m t ρ) (ht : Module.IsTorsion R A)
    (i : B →* G) (I : V →ₗ[R] A) (hi : ρ.comp i = (linear I).comp β)
    (a : B) (ha : a ∈ commutator B) (hne : (ρ (i a)).v ≠ 0)
    (p : ℤ[X]) (h1 : p.eval 1 = 1) (hdeg : 0 < p.natDegree)
    (hp : Irreducible (specialize t p)) (hy : specialize t p • (ρ (i a)).v = 0) :
    ∃ h l, Levels I h l ∧ l ≤ h ∧ ∀ k, h < k →
      ∃ f, Stage i m (i a) t β ρ I p l k f := by
  obtain ⟨h,l,hl⟩ := levels I ht
  refine ⟨h,l,hl,hl.le,?_⟩
  intro k hk
  let P := specialize t p
  let y := (1-(t:R)) • (ρ (i a)).v
  let u := (1-(t:R)) • (β a).v
  have hb : i a ∈ commutator G := map_derived i (d:=1) ha
  have he : M.wind (i a) = 1 := M.zero ⟨i a,hb⟩
  obtain ⟨f,hf,hd,hpoly⟩ := coefficients t p h1 hdeg (Nat.zero_lt_of_lt hk)
  obtain ⟨η,hη,hj,_⟩ := attach hρ (i a) hb P k _ _ _ hpoly
  have inc : Function.Injective (up P k y) := injective P k y hp.ne_zero
  have ha' : I (β a).v = (ρ (i a)).v :=
    congrArg (fun q : B →* Aff R A => (q a).v) hi.symm
  have hu : I u = y := by rw [show u = _ from rfl,map_smul,ha']
  obtain ⟨hnu,hyu⟩ := rescale I (β a).v P (1-(t:R)) (coprime t p h1 hdeg)
    (ha' ▸ hne : I (β a).v ≠ 0) (by rw [ha'];exact hy)
  refine ⟨f,hf,hd,Forward.injective M.wind m _ _ _ _ M.unit he hd,
    Forward.kernel M.wind m _ _ _ _ M.unit he hd i,inc,⟨?_,?_⟩,
    Nat.sub_pos_of_lt (lt_of_le_of_lt hl.le hk),η,hη,hj,?_⟩
  · intro n hn
    change Reaches ((up P k y).comp I) n ↔ n ≤ k
    rw [←hu,threshold P k I u hp hyu hnu,hl.ambient n hn]
    omega
  · exact fun n hn => (inside_inj I _ inc n).trans (hl.inside n hn)
  · rw [glue,← MonoidHom.comp_assoc,hj,MonoidHom.comp_assoc,hi,natural]
end BK.Aff
