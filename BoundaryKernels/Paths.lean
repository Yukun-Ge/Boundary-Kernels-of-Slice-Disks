import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
Use the actual fundamental groupoid of a topological space.
Our product is in traversal order. Mathlib's automorphism group uses the
other convention. Conversion to it reverses EVERY loop, including the band.
-/
noncomputable section
open CategoryTheory
namespace BK.Geo
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x y z : X}

abbrev Route (x y : X) := FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y
def Pi1 (x : X) := Route x x

instance : Group (Pi1 x) where
  mul a b := (a : Route x x) ≫ b
  one := 𝟙 (FundamentalGroupoid.mk x)
  inv a := Groupoid.inv (a : Route x x)
  mul_assoc := Category.assoc
  one_mul := Category.id_comp
  mul_one := Category.comp_id
  inv_mul_cancel := Groupoid.inv_comp

def route (p : Path x y) : Route x y := @Quotient.mk _ (Path.Homotopic.setoid x y) p
def loop (p : Path x x) : Pi1 x := route p

theorem route_trans (p : Path x y) (q : Path y z) :
    route (p.trans q) = route p ≫ route q := rfl

theorem route_symm (p : Path x y) : route p.symm = Groupoid.inv (route p) := rfl

theorem represented (a : Route x y) : ∃ p : Path x y, route p = a :=
  Quotient.exists_rep a

theorem loop_rep (a : Pi1 x) : ∃ p : Path x x, loop p = a := represented a

def toMathlib (x : X) : Pi1 x ≃* FundamentalGroup X x where
  toFun a := (⟨Groupoid.inv (a : Route x x), a, Groupoid.inv_comp _, Groupoid.comp_inv _⟩ :
    Aut (FundamentalGroupoid.mk x))
  invFun a := a.inv
  left_inv _ := rfl
  right_inv a := by
    apply Aut.ext
    change Groupoid.inv a.inv = a.hom
    rw [Groupoid.inv_eq_inv]
    exact (IsIso.inv_eq_of_hom_inv_id a.inv_hom_id)
  map_mul' a b := by
    apply Aut.ext
    change Groupoid.inv ((a : Route x x) ≫ b) = Groupoid.inv (b : Route x x) ≫
      Groupoid.inv (a : Route x x)
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp]

def travel (f : C(X,Y)) (p : Route x y) : Route (f x) (f y) :=
  Path.Homotopic.Quotient.mapFn p f

theorem travel_path (f : C(X,Y)) (p : Path x y) :
    travel f (route p) = route (p.map f.continuous) := rfl

theorem travel_trans (f : C(X,Y)) (p : Route x y) (q : Route y z) :
    travel f (p ≫ q) = travel f p ≫ travel f q := by
  obtain ⟨a,rfl⟩ := represented p
  obtain ⟨b,rfl⟩ := represented q
  rw [← route_trans, travel_path, Path.map_trans]
  rfl

theorem travel_inv (f : C(X,Y)) (p : Route x y) :
    travel f (Groupoid.inv p) = Groupoid.inv (travel f p) := by
  obtain ⟨a,rfl⟩ := represented p
  rfl

def induced (f : C(X,Y)) (x : X) : Pi1 x →* Pi1 (f x) where
  toFun a := travel f a
  map_one' := rfl
  map_mul' a b := travel_trans f a b

theorem induced_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (a : Pi1 x) :
    induced (g.comp f) x a = induced g (f x) (induced f x a) := by
  obtain ⟨p,rfl⟩ := loop_rep a
  rfl

theorem induced_id (a : Pi1 x) : induced (ContinuousMap.id X) x a = a := by
  obtain ⟨p,rfl⟩ := loop_rep a
  rfl

/-- A path from x to y pulls loops at y back to x. -/
def along (p : Route x y) : Pi1 y ≃* Pi1 x where
  toFun a := p ≫ (a : Route y y) ≫ Groupoid.inv p
  invFun b := Groupoid.inv p ≫ (b : Route x x) ≫ p
  left_inv a := by
    change Groupoid.inv p ≫ (p ≫ (a : Route y y) ≫ Groupoid.inv p) ≫ p = (a : Route y y)
    simp [Category.assoc]
  right_inv a := by
    change p ≫ (Groupoid.inv p ≫ (a : Route x x) ≫ p) ≫ Groupoid.inv p = (a : Route x x)
    simp [Category.assoc]
  map_mul' a b := by
    change p ≫ ((a : Route y y) ≫ b) ≫ Groupoid.inv p =
      (p ≫ (a : Route y y) ≫ Groupoid.inv p) ≫ p ≫ (b : Route y y) ≫ Groupoid.inv p
    simp [Category.assoc]

theorem along_map (f : C(X,Y)) (p : Route x y) (a : Pi1 y) :
    induced f x (along p a) = along (travel f p) (induced f y a) := by
  change travel f (p ≫ (a : Route y y) ≫ Groupoid.inv p) =
    travel f p ≫ travel f (a : Route y y) ≫ Groupoid.inv (travel f p)
  rw [travel_trans, travel_trans, travel_inv]


def jump (h : x = y) : Route x y := eqToHom (congrArg FundamentalGroupoid.mk h)

theorem along_jump (a : Pi1 x) : along (jump (rfl : x = x)) a = a := by
  change 𝟙 _ ≫ (a : Route x x) ≫ Groupoid.inv (𝟙 _) = (a : Route x x)
  simp [Groupoid.inv_eq_inv]

theorem coincide {f g : C(X,Y)} (h : f = g) (x : X) (a : Pi1 x) :
    along (jump (congrArg (fun k : C(X,Y) => k x) h)) (induced g x a) = induced f x a := by
  subst g
  exact along_jump _

/-- A strictly commuting square gives a based square, including its transport. -/
theorem square {W : Type} [TopologicalSpace W]
    (f : C(X,Y)) (g : C(X,Z)) (u : C(Y,W)) (v : C(Z,W))
    (h : u.comp f = v.comp g) (x : X) :
    ∃ d : Route (u (f x)) (v (g x)), ∀ a : Pi1 x,
      along d (induced v (g x) (induced g x a)) = induced u (f x) (induced f x a) := by
  refine ⟨jump (congrArg (fun k : C(X,W) => k x) h), fun a => ?_⟩
  rw [← induced_comp, ← induced_comp]
  exact coincide h x a

theorem split_inj (f : C(X,Y)) (r : C(Y,X)) (h : r.comp f = ContinuousMap.id X) (x : X) :
    Function.Injective (induced f x) := by
  intro a b e
  have t : induced (r.comp f) x a = induced (r.comp f) x b := by
    rw [induced_comp, induced_comp, e]
  rw [h, induced_id, induced_id] at t
  exact t

theorem homeo_bij (f : X ≃ₜ Y) (x : X) :
    Function.Bijective (induced (f : C(X,Y)) x) := by
  have hi : Function.Injective (induced (f : C(X,Y)) x) :=
    split_inj _ (f.symm : C(Y,X)) (ContinuousMap.ext fun _ => f.symm_apply_apply _) x
  refine ⟨hi, ?_⟩
  have e : (f.symm : C(Y,X)).comp (f : C(X,Y)) = ContinuousMap.id X :=
    ContinuousMap.ext fun _ => f.symm_apply_apply _
  let d := jump (congrArg (fun k : C(X,X) => k x) e)
  intro b
  refine ⟨(along d).symm (induced (f.symm : C(Y,X)) (f x) b), ?_⟩
  apply split_inj (f.symm : C(Y,X)) (f : C(X,Y))
    (ContinuousMap.ext fun _ => f.apply_symm_apply _) (f x)
  erw [← induced_comp (f : C(X,Y)) (f.symm : C(Y,X)) x, ← coincide e, induced_id]
  exact (along d).apply_symm_apply _

/-- Realize any specified class by an honest path between the chosen endpoints.
This step alone imposes no injectivity or smoothness on the representative. -/
theorem prescribe (a : Path x y) (b : Path x z) (w : Pi1 x) :
    ∃ γ : Path y z, loop ((a.trans γ).trans b.symm) = w := by
  obtain ⟨p,rfl⟩ := loop_rep w
  refine ⟨a.symm.trans (p.trans b), ?_⟩
  change route ((a.trans _).trans _) = route p
  simp only [route_trans, route_symm, Category.assoc, Groupoid.comp_inv, Category.comp_id]
  rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]

/-- Check transport with the same sign as the oriented saddle convention. -/
theorem transported (a : Path x y) (b : Path x z) (γ : Path y z)
    (m : Pi1 z) (w : Pi1 x) (hw : loop ((a.trans γ).trans b.symm) = w) :
    along (route (a.trans γ)) m = w * along (route b) m * w⁻¹ := by
  subst w
  rw [eq_mul_inv_iff_mul_eq]
  change (route (a.trans γ) ≫ (m : Route z z) ≫ Groupoid.inv (route (a.trans γ))) ≫
      route ((a.trans γ).trans b.symm) =
    route ((a.trans γ).trans b.symm) ≫ route b ≫ (m : Route z z) ≫ Groupoid.inv (route b)
  simp [route_trans, route_symm, Category.assoc, Groupoid.inv_eq_inv]

end BK.Geo

