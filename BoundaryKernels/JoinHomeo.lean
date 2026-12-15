import BoundaryKernels.Bridge

/-! Double mapping cylinders respect commuting homeomorphisms
of the two outer spaces. The seam cylinder is fixed pointwise. -/
noncomputable section
open Set
open scoped unitInterval
namespace BK.Geo.Bridge
variable {X Y X' Y' K : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace K]
  {a : C(K,X)} {b : C(K,Y)} {a' : C(K,X')} {b' : C(K,Y')}
  (f : X ≃ₜ X') (g : Y ≃ₜ Y') (l : ∀ k, f (a k) = a' k) (r : ∀ k, g (b k) = b' k)

def carry : C(J a b,J a' b') :=
  glue a b ((L a' b').comp (f : C(X,X'))) ((R a' b').comp (g : C(Y,Y'))) (edge a' b')
    (fun k => (low a' b' k).trans (congrArg (L a' b') (l k).symm))
    (fun k => (high a' b' k).trans (congrArg (R a' b') (r k).symm))

lemma reverse_eq {p : C(K,X)} {q : C(K,X')} (u : ∀ k, f (p k) = q k) :
    ∀ k, f.symm (q k) = p k := fun k => f.symm_apply_eq.mpr (u k).symm

lemma carry_L (x : X) : carry f g l r (L a b x) = L a' b' (f x) := rfl
lemma carry_R (y : Y) : carry f g l r (R a b y) = R a' b' (g y) := rfl
lemma carry_edge (p : K × I) : carry f g l r (edge a b p) = edge a' b' p := rfl

lemma carry_back (u : ∀ k, f.symm (a' k) = a k) (v : ∀ k, g.symm (b' k) = b k) :
    Function.LeftInverse (carry f.symm g.symm u v) (carry f g l r) := by
  intro z
  refine casesJ a b (P:=fun t => carry f.symm g.symm u v (carry f g l r t) = t) ?_ ?_ ?_ z
  · intro x;rw [carry_L,carry_L,f.symm_apply_apply]
  · intro y;rw [carry_R,carry_R,g.symm_apply_apply]
  · intro x t;rw [carry_edge,carry_edge]

def transportJ : J a b ≃ₜ J a' b' where
  toFun := carry f g l r
  invFun := carry f.symm g.symm (reverse_eq f l) (reverse_eq g r)
  left_inv := carry_back f g l r (reverse_eq f l) (reverse_eq g r)
  right_inv := carry_back f.symm g.symm (reverse_eq f l) (reverse_eq g r) l r
  continuous_toFun := (carry f g l r).continuous
  continuous_invFun := (carry f.symm g.symm (reverse_eq f l) (reverse_eq g r)).continuous

lemma transport_L (x : X) : transportJ f g l r (L a b x) = L a' b' (f x) := rfl
lemma transport_R (y : Y) : transportJ f g l r (R a b y) = R a' b' (g y) := rfl
lemma transport_seam (p : K × I) : transportJ f g l r (edge a b p) = edge a' b' p := rfl

end BK.Geo.Bridge
