import BoundaryKernels.SkinStar

noncomputable section
open Set Filter Topology Function
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Skin
open Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000


namespace Example

def ray (p : D) (t : ℝ) : W := (((t*p.1-1,0),t*p.2),t*(1-‖p‖))
def disk : C(Disc,W) := ⟨fun p => ray p.val (radius p),by
  have c := continuous_choice
  unfold ray;fun_prop⟩
def length (x : W) := ‖(x.1.1.1+1,x.1.2)‖+x.2
def coord (x : W) : D := (length x)⁻¹ • (x.1.1.1+1,x.1.2)
lemma len (p : D) {s : ℝ} (a : 0 ≤ s) : length (ray p s) = s := by
  change ‖(s*p.1-1+1,s*p.2)‖+s*(1-‖p‖) = _
  rw [sub_add_cancel]
  change ‖s • p‖+s*(1-‖p‖) = _
  rw [norm_smul_of_nonneg a];ring
lemma recover (p : Disc) : coord (disk p) = p.val := by
  change coord (ray p.val (radius p)) = _
  rw [coord,len p.val (rad_pos p).le]
  change (radius p)⁻¹ • (radius p*p.val.1-1+1,radius p*p.val.2) = _
  rw [sub_add_cancel]
  exact inv_smul_smul₀ (rad_pos p).ne' p.val

lemma val_ray (p : D) (s : ℝ) :
    cored (ray p s).1.1.1 (ray p s).1.2 (ray p s).2 = height p s := by
  simp [cored,ray,height]
lemma onto (x : W) (h : x ∈ core) : x ∈ range disk := by
  obtain ⟨u,y,v⟩ := h
  let z : D := (x.1.1.1+1,x.1.2)
  have l : 0 < length x := by
    change 0 < ‖z‖+x.2
    by_contra! e
    have b := norm_eq_zero.mp (show ‖z‖ = 0 by linarith [norm_nonneg z])
    have a : x.1.1.1+1 = 0 := congrArg Prod.fst b
    have j : x.1.2 = 0 := congrArg Prod.snd b
    have k : x.2 = 0 := by linarith [norm_nonneg z]
    norm_num [cored,a,j,k] at v
  have n : ‖coord x‖ = ‖z‖/length x := by
    rw [coord,norm_smul_of_nonneg (inv_pos.mpr l).le,div_eq_inv_mul]
  have k : ‖coord x‖ ≤ 1 := by
    rw [n,div_le_iff₀ l,one_mul]
    exact le_add_of_nonneg_right u
  let p : Disc := ⟨coord x,(inside _).mpr k⟩
  have rr : ray p.val (length x) = x := by
    have a : length x • coord x = z := smul_inv_smul₀ l.ne' z
    have b : length x*(coord x).1 = x.1.1.1+1 := congrArg Prod.fst a
    have j : length x*(coord x).2 = x.1.2 := congrArg Prod.snd a
    refine Prod.ext (Prod.ext (Prod.ext ?_ y.symm) j) ?_
    · change length x*(coord x).1-1 = _
      linarith
    change length x*(1-‖coord x‖) = _
    rw [mul_sub,mul_one,n,mul_div_cancel₀ _ l.ne']
    change ‖z‖+x.2-‖z‖ = _
    ring
  have g : height p.val (length x) = 1 := by rw [←val_ray,rr,v]
  have e := unique_rad p.val (rad_pos p).le l.le (rad_spec p).2 g
  exact ⟨p,(congrArg (ray p.val) e).trans rr⟩

theorem proper : ProperDisk cap.core disk := by
  have i : Injective disk := by
    intro p q h
    exact Subtype.ext ((recover p).symm.trans ((congrArg coord h).trans (recover q)))
  have n (p : Disc) : 0 ≤ (disk p).2 :=
    mul_nonneg (rad_pos p).le (sub_nonneg.mpr (small p))
  refine ⟨emb i,Set.Subset.antisymm ?_ (fun x h => onto x h),fun p => ⟨n p,?_⟩⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨n p,rfl,(val_ray _ _).trans (rad_spec p).2⟩
  change radius p*(1-‖p.val‖) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (rad_pos p).ne',sub_eq_zero,eq_comm]
end Example

end BK.Geo.Skin
