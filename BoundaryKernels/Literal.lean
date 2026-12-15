import BoundaryKernels.Rows
import BoundaryKernels.Relabel

/-! Defect of the explicitly specified tree, without using interpolation. -/
namespace BK.Square.Tree
open Triangle

theorem outside (q : T →* S) (h : q ∉ chosen) : Extends (boundary explicit) (q.comp old) := by
  rw [boundary,boundary_extension old old_onto,inc]
  apply (Attach.extends_iff _ _ _ q).mpr
  refine ⟨q μ,?_⟩
  have hb := congrArg q relation
  simp only [map_mul] at hb
  have dis : ¬triangle (q μ*q ν*q μ) (q μ*q ν) := by
    simpa only [chosen,Set.mem_setOf_eq,a,b,map_mul] using h
  have hc := (tested _ _ hb).resolve_right dis
  have hn : band explicit (letters (q μ) (q ν)) (q μ) (q μ) = 1 := by
    exact neutral (letters (q μ) (q ν)) (tr (q μ) (q μ)) (fun n => by simp [tr]) hc
      w5_0 (conjugate [] w5_1) [false,false,true,false]
  simp only [c,map_letters,rel_iff,hn,one_mul,inv_one,mul_one]

theorem literal_count : defect (boundary explicit) S = 120 := by
  obtain ⟨p,hp,bad⟩ := explicit_result.1
  rw [same_kernel] at hp
  obtain ⟨q,rfl⟩ := factor_old old old_onto p hp
  have hq : q ∈ chosen := by
    by_contra e
    exact bad (outside q e)
  have iff' (r : T →* S) : Extends (boundary explicit) (r.comp old) ↔ r ∉ chosen := by
    refine ⟨?_,outside r⟩
    rintro ⟨f,hf⟩ hr
    obtain ⟨g,hg⟩ := orbit q hq r hr
    apply bad
    refine ⟨(act g).symm.toMonoidHom.comp f,?_⟩
    rw [MonoidHom.comp_assoc,hf,←hg]
    exact MonoidHom.ext fun u => (act g).symm_apply_apply _
  obtain ⟨e⟩ := prescribed_count old old_onto (inc explicit) (same_kernel explicit) chosen iff'
  exact (Nat.card_congr e.symm).trans Triangle.count
end BK.Square.Tree
