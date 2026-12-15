import BoundaryKernels.TrefoilModule
import BoundaryKernels.GeneralCover

/-! Example 4.4. The generators, inclusion, and two-sided linear inverse are specified. -/
noncomputable section
namespace BK.Rational
open Height Aff
attribute [local instance] pid
def y := (1-(t:L)) • gen p

lemma restore (a : Cyc p) : (t:L) • ((1-(t:L)) • a) = a := by
  have eq : (t:L) * (1-(t:L)) = 1-p := by unfold p; ring
  rw [←mul_smul,eq,sub_smul,one_smul,killed,sub_zero]

theorem y_ne : y ≠ 0 := by
  intro h
  exact neq ((restore (gen p)).symm.trans (by rw [show (1-(t:L)) • gen p = 0 from h,smul_zero]))

lemma inverse {D : Type} [AddCommGroup D] [Module L D] {a : D} (h : p • a = 0) :
    (1-(t:L)) • ((t:L) • a) = a := by
  have eq : (1-(t:L)) * (t:L) = 1-p := by unfold p;ring
  rw [←mul_smul,eq,sub_smul,one_smul,h,sub_zero]

theorem cyclic (k : ℕ) :
    ∃ e : Plus p k y ≃ₗ[L] Cyc (p^(k+1)), e (Z p k y) = gen (p^(k+1)) ∧
      ∀ x, (∃ a, e (up p k y a) = x) ↔ (∃ b, p^k • b = x) := by
  let z := gen (p^(k+1))
  let Z' := Z p k y
  have hz : p • (p^k • z) = 0 := by rw [←mul_smul,←pow_succ',killed]
  have hz' : p^(k+1) • Z' = 0 := by
    rw [pow_succ',mul_smul,show Z' = Z p k y from rfl,←equation,←map_smul,killed,map_zero]
  obtain ⟨f,hf⟩ := evaluate p ((t:L) • (p^k • z)) (by rw [smul_comm,hz,smul_zero])
  have hfy : f y = p^k • z := by rw [y,map_smul,hf,inverse hz]
  obtain ⟨F,hF,hZ⟩ := linear_extend p k y f z hfy
  obtain ⟨G,hG⟩ := evaluate _ Z' hz'
  have g : G z = Z' := hG
  have fg : G.comp F = LinearMap.id := by
    apply linear_agree
    · rw [LinearMap.comp_assoc,hF]
      apply LinearMap.ext
      intro a
      obtain ⟨s,rfl⟩ := spans_cyc _ a
      rw [map_smul,map_smul,LinearMap.comp_apply,hf,map_smul,map_smul,g]
      change _ = s • up p k y (gen p)
      rw [show Z' = Z p k y from rfl,←equation,←map_smul,show (t:L) • y = gen p from restore _]
    · rw [LinearMap.comp_apply,hZ,g];rfl
  have gf : F.comp G = LinearMap.id := by
    apply LinearMap.ext
    intro a
    obtain ⟨s,rfl⟩ := spans_cyc _ a
    rw [map_smul,map_smul,LinearMap.comp_apply,hG]
    exact congrArg (s • ·) hZ
  let e : Plus p k y ≃ₗ[L] Cyc (p^(k+1)) :=
    { F with invFun := G
             left_inv := fun a => DFunLike.congr_fun fg a
             right_inv := fun a => DFunLike.congr_fun gf a }
  refine ⟨e,hZ,?_⟩
  intro x
  have h (a) : e (up p k y a) = f a := DFunLike.congr_fun hF a
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨s,rfl⟩ := spans_cyc _ a
    refine ⟨s • ((t:L) • z),?_⟩
    rw [h,map_smul,hf,smul_comm (p^k),smul_comm (p^k)]
  · rintro ⟨a,rfl⟩
    obtain ⟨s,rfl⟩ := spans_cyc _ a
    exact ⟨s • y, by rw [h,map_smul,hfy,smul_comm]⟩

theorem initial : Exact (LinearMap.id : Cyc p →ₗ[L] Cyc p) 0 := by
  intro n
  constructor
  · rintro ⟨q,_,a,ha,ht,x,hx⟩
    by_contra! h
    rcases irr.isCoprime_or_dvd q with hc|hd
    · exact (rescale (LinearMap.id : Cyc p →ₗ[L] Cyc p) a p q hc ha
        (killed _ _)).1 (by rw [map_smul,ht])
    · obtain ⟨s,hs⟩ := hd.trans (dvd_pow_self q (Nat.ne_of_gt h))
      exact ha (hx.trans (by rw [hs,mul_smul,killed]))
  · intro e
    have E : n = 0 := by omega
    exact ⟨p,irr,gen p,neq,killed _ _,gen p,by rw [E,pow_zero,one_smul];rfl⟩

theorem values (k : ℕ) : Levels (up p k y) k 0 := by
  let I : Cyc p →ₗ[L] Cyc p := LinearMap.id
  have h := exact_max p k I y irr (killed _ _) y_ne initial
  rw [max_eq_left (Nat.zero_le k)] at h
  refine ⟨fun n _ => h n,?_⟩
  intro n hn
  have e := inside_inj I (up p k y) (injective p k y irr.ne_zero) n
  exact e.trans ⟨fun a => (initial n).mp (outside I a),fun a => (not_le_of_gt hn a).elim⟩

open Square
theorem first_raw : Forward.raw μ (fun _ => 0) 1 1 (c false) =
    Attach.raw Square.linear c μ := by
  simp [Forward.raw,Forward.relation,Forward.word,Forward.blocks,Forward.gen,
    Attach.raw,rel,band,Square.linear,Word.eval,tr]

theorem marked_first :
    ∃ η : Square.Disk Square.linear →* Aff L (Plus p 1 y),
      Represents (inc Square.linear μ) t η ∧ η.comp (boundary Square.linear) =
        (Aff.linear (up p 1 y)).comp (paint.comp old) ∧ Levels (up p 1 y) 1 0 := by
  have hf : 1 - (1-(t:L)) * poly t (fun _ => 0) 1 1 = p^1 := by simp [poly,p]; ring
  have hu : (paint (c false)).v = gen p := by
    change (paint (ν * μ⁻¹)).v = _
    rw [map_mul,map_inv,paint,rep_nu,rep_mu,N,mul_inv_cancel_right];rfl
  have h := attach model (c false) (in_derived false) p 1 _ _ _ hf
  rw [hu] at h
  let prop (r : Attach.Pre T) :=
    ∃ η : Geo.Grid.presented r →* Aff L (Plus p 1 y),
      Represents (Geo.Grid.old r μ) t η ∧ η.comp ((Geo.Grid.old r).comp old) =
        (Aff.linear (up p 1 y)).comp (paint.comp old) ∧ Levels (up p 1 y) 1 0
  change prop (Attach.raw Square.linear c μ)
  rw [←first_raw]
  obtain ⟨η,hη,he,_⟩ := h
  exact ⟨η,hη,congrArg (fun f : T →* Aff L (Plus p 1 y) => f.comp old) he,values 1⟩
end BK.Rational
