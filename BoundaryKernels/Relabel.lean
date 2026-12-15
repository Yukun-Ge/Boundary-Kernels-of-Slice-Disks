import BoundaryKernels.Leaves

namespace BK.Square.Tree
open Triangle Function Subgroup
abbrev P := Equiv.Perm (Fin 5)
def act (g : P) : MulAut S := MulAut.conjNormal g

theorem fixes (g : P) (h : ∀ a : S, act g a = a) : g = 1 := by
  have hc (a : S) (x : Fin 5) : g (a.val x) = a.val (g x) := by
    have e := congrArg (fun t : S => t.val) (h a)
    change g * a.val * g⁻¹ = a.val at e
    rw [mul_inv_eq_iff_eq_mul] at e
    exact DFunLike.congr_fun e x
  have hf : g 4 = 4 := by
    have h4 : g13.val 4 = 4 := by decide +kernel
    exact (show ∀ y : Fin 5, g13.val y = y → y = 4 by decide +kernel)
      _ ((hc g13 4).symm.trans (congrArg g h4))
  have range : ∀ y : Fin 5, ∃ n : Fin 5, (g23.val ^ n.val) 4 = y := by decide +kernel
  apply Equiv.ext
  intro y
  obtain ⟨n,hn⟩ := range y
  subst y
  have e := hc (g23^n.val) 4
  rw [hf] at e
  exact e

theorem orbit (q : T →* S) (hq : q ∈ chosen) (r : T →* S) (hr : r ∈ chosen) :
    ∃ g : P, (act g).toMonoidHom.comp q = r := by
  let f : P → ↥chosen := fun g => ⟨_,selection.2 q hq (act g)⟩
  have hi : Injective f := by
    intro g h e
    have he : ∀ x : S, act g x = act h x := by
      intro x
      obtain ⟨a,rfl⟩ := generates q hq x
      exact congrArg (fun t : ↥chosen => t.val a) e
    apply inv_mul_eq_one.mp
    apply fixes
    intro a
    change (MulAut.conjNormal (H := alternatingGroup (Fin 5)) (g⁻¹*h)) a = a
    rw [map_mul,map_inv]
    change (act g).symm (act h a) = a
    rw [←he,MulEquiv.symm_apply_apply]
  letI := trefoil_fg
  letI : Finite (T →* S) := Interp.finite_hom
  have card : Nat.card P = Nat.card ↥chosen := by
    rw [count,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin];rfl
  obtain ⟨g,hg⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,card⟩).2 ⟨r,hr⟩
  exact ⟨g,congrArg Subtype.val hg⟩

theorem eval_comm (c : Bool → S) (z : ℕ → S) (hz : ∀ n, z n = 1)
    (hc : c false * c true = c true * c false) (u v : Word Bool) :
    Commute (u.eval c z) (v.eval c z) := by
  have aux (s : S) (hs : ∀ i, Commute s (c i)) (w : Word Bool) :
      Commute s (w.eval c z) := by
    induction w with
    | coeff i => exact hs i
    | var n => rw [Word.eval,hz]; exact Commute.one_right _
    | one => exact Commute.one_right _
    | inv _ h => exact h.inv_right
    | mul _ _ a b => exact a.mul_right b
  apply aux
  intro i
  apply Commute.symm
  apply aux
  intro j
  cases i <;> cases j
  · exact Commute.refl _
  · exact hc
  · exact hc.symm
  · exact Commute.refl _

theorem neutral (c : Bool → S) (z : ℕ → S) (hz : ∀ n, z n = 1)
    (hc : c false * c true = c true * c false)
    (w v : Word Bool) (s : List Bool) :
    (conjugate s (bracket w v)).eval c z = 1 := by
  have h := (eval_comm c z hz hc w v).eq
  simp only [conjugate,bracket,Word.eval,h,mul_inv_cancel_right,mul_inv_cancel,mul_one]
end BK.Square.Tree
