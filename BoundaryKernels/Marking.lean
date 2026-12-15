import BoundaryKernels.Spine

/-! Transport individual extension tests, cardinalities and stable
equivalence through an isomorphism commuting with the boundary map. -/
namespace BK.Geo.Split
variable {B G H F : Type} [Group B] [Group G] [Group H] [Group F]
  {u : B →* G} {v : B →* H}

def Same (a : B →* G) (b : B →* H) := ∃ e : G ≃* H, ∀ t, e (a t) = b t
namespace Same
variable (h : Same u v)
include h

theorem kernel : v.ker = u.ker := by
  obtain ⟨e,he⟩ := h
  ext a
  rw [MonoidHom.mem_ker,←he,e.map_eq_one_iff]
  rfl

theorem test (q : B →* F) : Extends v q ↔ Extends u q := by
  obtain ⟨e,he⟩ := h
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.comp e.toMonoidHom,MonoidHom.ext fun a => congrArg f (he a)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.comp e.symm.toMonoidHom,MonoidHom.ext fun a =>
      congrArg f (e.symm_apply_eq.mpr (he a).symm)⟩

theorem counts (T : Type) [Group T] : defect v T = defect u T := by
  obtain ⟨e,he⟩ := h
  let E : Failures u T ≃ Failures v T := failureEquiv (MulEquiv.refl _) e he
  exact Nat.card_congr E.symm

theorem blocked (T : Type) [Group T] : Blocked v T ↔ Blocked u T := by
  simp only [Blocked,h.kernel,h.test]

theorem least {n : ℕ} (hl : LeastOrder u n) : LeastOrder v n := by
  obtain ⟨⟨T,g,f,hn,hF⟩,hm⟩ := hl
  exact ⟨⟨T,g,f,hn,(h.blocked T).mpr hF⟩,fun T _ _ ht e => hm T ht ((h.blocked T).mp e)⟩

end Same
end BK.Geo.Split
