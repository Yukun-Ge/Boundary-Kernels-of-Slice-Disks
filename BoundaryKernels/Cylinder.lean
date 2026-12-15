import BoundaryKernels.Paths

/-! The exterior of a product disk, before rounding corners.
Take X to be the arc exterior and S to be its outer boundary portion.
The definitions require no regularity assumptions on X or on S. -/
noncomputable section
open scoped unitInterval
namespace BK.Geo.Cylinder
variable {X : Type} [TopologicalSpace X]

def base (x : X) : X × I := (x,0)

def floorMap (X : Type) [TopologicalSpace X] : C(X,X × I) :=
  ⟨base, continuous_id.prodMk continuous_const⟩

def proj (X : Type) [TopologicalSpace X] : C(X × I,X) := ⟨Prod.fst, continuous_fst⟩

/-- Bottom, side and top. In the ball model X is the complement of the arc. -/
def wall (S : Set X) : Set (X × I) := {p | p.2 = 0 ∨ p.1 ∈ S ∨ p.2 = 1}

def bottom (S : Set X) : C(X, wall S) :=
  ⟨fun x => ⟨base x,Or.inl rfl⟩, (floorMap X).continuous.subtype_mk _⟩

def incl (S : Set X) : C(wall S,X × I) := ⟨Subtype.val, continuous_subtype_val⟩

def flatten (X : Type) [TopologicalSpace X] : C(X × I,X × I) :=
  (floorMap X).comp (proj X)

/-- Shrink only the I-coordinate of the loop, fixing its endpoints throughout. -/
def shrink {x : X} (p : Path (base x) (base x)) :
    Path.Homotopy (p.map (flatten X).continuous) p where
  toFun st := ((p st.2).1, st.1 * (p st.2).2)
  continuous_toFun := by
    have h := p.continuous.comp (continuous_snd (X := I))
    apply h.fst.prodMk
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp h.snd)) _
  map_zero_left t := by
    change ((p t).1, (0 : I) * (p t).2) = ((p t).1, (0 : I))
    rw [zero_mul]
  map_one_left t := by
    change ((p t).1, (1 : I) * (p t).2) = p t
    rw [one_mul]
  prop' s := by
    intro t ht
    change ((p t).1, s * (p t).2) = ((p t).1, (0 : I))
    rcases ht with h|h
    · subst t
      rw [p.source]
      exact Prod.ext rfl (mul_zero _)
    · change t = 1 at h
      subst t
      rw [p.target]
      exact Prod.ext rfl (mul_zero _)

theorem floor_proj {x : X} (a : Pi1 (base x)) :
    induced (floorMap X) x (induced (proj X) (base x) a) = a := by
  obtain ⟨p,rfl⟩ := loop_rep a
  exact @Quotient.sound _ (Path.Homotopic.setoid _ _) _ _ ⟨shrink p⟩

def collapse (x : X) : Pi1 (base x) ≃* Pi1 x where
  toFun := induced (proj X) (base x)
  invFun := induced (floorMap X) x
  left_inv := floor_proj
  right_inv a := by
    obtain ⟨p,rfl⟩ := loop_rep a
    rfl
  map_mul' := map_mul _

theorem onto (S : Set X) (x : X) :
    Function.Surjective (induced (incl S) (bottom S x)) := by
  intro a
  refine ⟨induced (bottom S) x (induced (proj X) (base x) a), ?_⟩
  rw [← induced_comp]
  exact floor_proj a

/-- Removing a vertical subset from the ambient cylinder gives precisely
the product of its complement with the interval. -/
def exterior (A : Set X) : (↥{p : X × I | p.1 ∉ A}) ≃ₜ ((↥Aᶜ) × I) where
  toFun p := (⟨p.val.1, p.property⟩,p.val.2)
  invFun p := ⟨(p.1.val,p.2),p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end BK.Geo.Cylinder

