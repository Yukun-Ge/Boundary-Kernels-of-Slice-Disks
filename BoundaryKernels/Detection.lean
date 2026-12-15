import BoundaryKernels.Prescription

/-! Exact counts under arbitrary changes of marking and independent
stabilizations. The least detecting order is handled as a predicate. -/
noncomputable section
namespace BK
open Function
variable {B B' G H F : Type} [Group B] [Group B'] [Group G] [Group H] [Group F]
  {i : B →* G} {k : B' →* H}

def moveFailure (a : B ≃* B') (b : G ≃* H) (h : ∀ t, b (i t) = k (a t))
    (p : Failures i F) : Failures k F := by
  refine ⟨p.val.comp a.symm.toMonoidHom,?_,?_⟩
  · intro t ht
    apply p.property.1
    apply b.injective
    change b (i (a.symm t)) = b 1
    rw [h,a.apply_symm_apply,map_one]
    exact ht
  · rintro ⟨q,hq⟩
    refine p.property.2 ⟨q.comp b.toMonoidHom,MonoidHom.ext fun x => ?_⟩
    change q (b (i x)) = p.val x
    rw [h]
    exact (DFunLike.congr_fun hq (a x)).trans (congrArg _ (a.symm_apply_apply _))

def failureEquiv (a : B ≃* B') (b : G ≃* H) (h : ∀ t, b (i t) = k (a t)) :
    Failures i F ≃ Failures k F where
  toFun := moveFailure a b h
  invFun := moveFailure a.symm b.symm (fun x => by rw [← h (a.symm x) |>.trans
    (congrArg k (a.apply_symm_apply x)),b.symm_apply_apply])
  left_inv p := Subtype.ext (MonoidHom.ext (fun x => congrArg p.val (a.symm_apply_apply x)))
  right_inv p := Subtype.ext (MonoidHom.ext (fun x => congrArg p.val (a.apply_symm_apply x)))

theorem Sphere.defect_eq {S : Type} [Group S] (s : Sphere S) (m : G) (i : B →* G) :
    defect (s.stabilize m i) F = defect i F := by
  simp only [defect,Failures,stabilize_kernel,stabilize_extends]

theorem StableIso.count {m : G} {n : H} (t : StableIso i k m n) (F : Type) [Group F] :
    defect i F = defect k F := by
  obtain ⟨S,T,g,h,s,v,a,b,hb⟩ := t
  rw [← s.defect_eq m,← v.defect_eq n]
  exact Nat.card_congr (failureEquiv a b hb)

theorem StableIso.detects {m : G} {n : H} (t : StableIso i k m n) (F : Type) [Group F] :
    Blocked i F ↔ Blocked k F := by
  obtain ⟨S,T,g,h,s,v,a,b,hb⟩ := t
  rw [← s.stabilize_blocked m,← v.stabilize_blocked n]
  refine ⟨transport a b hb,transport a.symm b.symm ?_⟩
  intro x
  exact b.symm_apply_eq.mpr ((congrArg _ (a.apply_symm_apply x).symm).trans (hb _).symm)

theorem StableIso.least {m : G} {n : H} (t : StableIso i k m n) (r : ℕ) :
    LeastOrder i r ↔ LeastOrder k r := by
  unfold LeastOrder
  simp only [t.detects]

theorem LeastOrder.unique {r s : ℕ} (h : LeastOrder i r) (g : LeastOrder i s) : r = s := by
  obtain ⟨⟨R,u,v,hr,a⟩,b⟩ := h
  obtain ⟨⟨S,w,x,hs,c⟩,d⟩ := g
  exact le_antisymm (le_of_not_gt (fun e => b S (hs.trans_lt e) c))
    (le_of_not_gt (fun e => d R (hr.trans_lt e) a))

theorem LeastOrder.separates {r s : ℕ} (h : LeastOrder i r) (g : LeastOrder k s)
    (e : r ≠ s) (m : G) (n : H) : ¬ StableIso i k m n :=
  fun t => e (((t.least r).mp h).unique g)

theorem LeastOrder.no_onto {r : ℕ} (h : LeastOrder i r) (hk : Surjective k)
    (m : G) (n : H) : ¬ StableIso i k m n := by
  obtain ⟨F,u,v,_,a⟩ := h.1
  exact excludes_onto a k hk m n
end BK
