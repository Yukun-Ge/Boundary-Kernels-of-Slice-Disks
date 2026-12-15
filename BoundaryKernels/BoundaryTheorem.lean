import BoundaryKernels.CompactCap

/-! Main result in expanded form. The boundary is the literal map
x ↦ (x,0). The input cap begins eight units later. -/
noncomputable section
open Set Monoid.Coprod
open scoped unitInterval
namespace BK.Geo.Round
open Arc Grid Split Split.Ends
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000

def column (O : Set E) : Cap O where
  core := {p | p.1 ∉ O ∧ 0 ≤ p.2}
  trace x := by simp
lemma column_collar (O : Set E) : (column O).Collared := by
  refine ⟨1,one_pos,fun r t l _ => ?_⟩
  simp [column,l]

instance column_pc (O : Set E) [PathConnectedSpace O] :
    PathConnectedSpace (column O).openPart := by
  let f : ↥O × ℝ → (column O).openPart := fun p => ⟨(p.1.val,max 0 p.2),
    le_max_left ..,fun u => u.1 p.1.property⟩
  have v : Function.Surjective f := by
    intro p
    have r : p.val.1 ∈ O := Classical.byContradiction fun g => p.property.2 ⟨g,p.property.1⟩
    exact ⟨(⟨p.val.1,r⟩,p.val.2),Subtype.ext (Prod.ext rfl (max_eq_right p.property.1))⟩
  letI : PathConnectedSpace (↥O × ℝ) := by
    refine ⟨⟨(Classical.arbitrary O,0)⟩,fun x y => ?_⟩
    let l : Path x.2 y.2 :=
      ⟨⟨fun s => (1-(s:ℝ))*x.2+s*y.2,by fun_prop⟩,by simp,by simp⟩
    exact ⟨(PathConnectedSpace.somePath x.1 y.1).prod l⟩
  exact v.pathConnectedSpace (by unfold f;fun_prop)

theorem expanded {O : Set E} (h : Old O) [PathConnectedSpace O] :
    ∃ (d : ℝ) (j : Fusion.Gap (space O) d) (b : Room O d)
      (A : Path (Split.o h j) (Split.far j)),
    ∀ w : Attach.Pre (Pi1 (anchorOld h j)),
    ∃ (m : Design O) (γ : Path (Fusion.start j) (Fusion.stop j))
      (l : Path (Fusion.start j) m.a.centre) (r : Path (Fusion.stop j) m.a.centre),
      Charts O h m ∧ OnBand j m.a γ ∧ Pieces γ l r ∧
      bandClass h j A γ = identify h j (backWord h j w) ∧
      Xend h j m.a r = fresh h j ∧
      Mend h j m.a A l = Split.add h j (mu h j A (oldTriangle j b)) ∧
      ∀ D : Cap O, (∀ x : O, (actual m D x).val = (x.val,0)) ∧
        (IsCompact D.core → IsCompact (removed m.c m.a D)) ∧
        (D.Collared → ∃ ε : ℝ, 0 < ε ∧ ∀ x t, 7 ≤ t → t ≤ 8+ε →
          ((x,t) ∈ body m D ↔ x ∈ O)) ∧
        (∀ x : O, overall h m D (freeMap h m.a D.initial x) = actual m D x) ∧
        (PathConnectedSpace D.openPart →
          let f := induced D.initial (anchorOld h j)
          let B := cap f w
          let R := Attach.fresh * B * (inl (f (peripheral h j b A)))⁻¹ * B⁻¹
          ∃ Φ : presented R ≃* Pi1 (actual m D (anchorOld h j)),
          ∀ t, Φ (old R (f t)) = induced (actual m D) (anchorOld h j) t) := by
  obtain ⟨d,j,b,A,H⟩ := all_words h
  refine ⟨d,j,b,A,fun w => ?_⟩
  obtain ⟨m,M⟩ := H w
  obtain ⟨γ,l,r,⟨C,P,Q⟩,L,V⟩ := (M (column O)).2.1.1.1.1.1
  refine ⟨m,γ,l,r,charts h m,C,P,Q,L,V,fun D =>
    ⟨fun _ => rfl,compact h m D,attach_collared m D,free_pointwise h m D,?_⟩⟩
  intro pc f B R
  letI := pc
  have e : cap (boundaryGroup h j D.initial) (wordRel (peripheral h j b A) w) = R := by
    unfold R B wordRel
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,cap,fresh_value]
    rfl
  exact rewrite_same e (M D).2.2

theorem axis_sample :
    ∃ (d : ℝ) (j : Fusion.Gap (space axisFree) d) (b : Room axisFree d)
      (A : Path (Split.o axisOld j) (Split.far j)),
    SmoothInput axisFree ∧ (column axisFree).Collared ∧
      ∀ w : Attach.Pre (Pi1 (anchorOld axisOld j)), ∃ m : Design axisFree,
      Realizes axisOld m (column axisFree) j b A w := by
  obtain ⟨d,j,b,A,H⟩ := all_words axisOld
  refine ⟨d,j,b,A,axisInput,column_collar _,fun w => ?_⟩
  obtain ⟨m,k⟩ := H w
  exact ⟨m,k _⟩

end BK.Geo.Round
