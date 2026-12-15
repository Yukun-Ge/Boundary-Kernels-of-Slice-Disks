import BoundaryKernels.RoundedModel

/-! Compact input gives compact deleted pieces. This argument works
for any compact cap with the indicated bottom section. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval Topology ContDiff
namespace BK.Geo.Round
open Grid Arc
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Split
variable {O : Set E} (D : Cap O)
lemma compact_bottom (k : IsCompact D.core) : IsCompact Oᶜ := by
  let H := {p : W | p.2 = 0}
  have c : IsClosed H := isClosed_eq continuous_snd continuous_const
  have e : Oᶜ = Prod.fst '' (D.core ∩ H) := by
    ext x
    change x ∉ O ↔ _
    constructor
    · intro n
      exact ⟨(x,0),⟨Classical.byContradiction fun b => n ((D.trace x).mp b),rfl⟩,rfl⟩
    rintro ⟨⟨x,t⟩,⟨v,u⟩,rfl⟩
    change t = 0 at u
    subst t
    exact fun m => (D.trace x).mpr m v
  rw [e]
  exact (k.inter_right c).image continuous_fst

lemma compact_oldSlit (k : IsCompact Oᶜ) : IsCompact (oldSlit O)ᶜ := by
  have u : (oldSlit O)ᶜ = Oᶜ ∪ home '' Cuff.tile := by
    ext r
    obtain ⟨p,rfl⟩ := home.surjective r
    rw [mem_union,home.injective.mem_set_image]
    change ¬(home p ∈ O ∧ (p.1.2 ≠ 0 ∨ Out (home p))) ↔
      home p ∉ O ∨ p ∈ Cuff.tile
    rw [show Out (home p) ↔ _ from outside_iff (p,(0:I))]
    have j (z : ℝ) : z^2 ≤ 1 ↔ z ∈ Icc (-1:ℝ) 1 := by
      constructor
      · intro h;constructor <;> nlinarith
      rintro ⟨l,h⟩;nlinarith
    simp only [X,Z,Cuff.tile,mem_setOf_eq,not_and_or,not_or,not_le,not_ne_iff,not_lt,j]
    tauto
  rw [u]
  exact k.union (Cuff.compact.image home.continuous)

lemma open_step (s : Cut.Step E) (l : IsOpen s.A) (r : IsOpen s.B) :
    IsOpen (Cut.body s) := by
  have v : Continuous (fun p : P => (p.2:ℝ)) := continuous_snd.subtype_val
  exact (s.op.preimage continuous_fst).union
    (((isOpen_lt v continuous_const).inter (l.preimage continuous_fst)).union
    ((isOpen_lt continuous_const v).inter (r.preimage continuous_fst)))

lemma compact_step (s : Cut.Step E) (l : IsOpen s.A) (r : IsOpen s.B)
    (k : IsCompact s.Zᶜ) (e : P ≃ₜ P) : IsCompact (carry e (Cut.body s))ᶜ := by
  have o : IsOpen (carry e (Cut.body s)) := (open_step s l r).preimage e.symm.continuous
  apply ((k.prod (isCompact_univ (X:=I))).image e.continuous).of_isClosed_subset o.isClosed_compl
  intro p hp
  exact ⟨e.symm p,⟨fun h => hp (.inl h),mem_univ _⟩,e.apply_symm_apply p⟩

variable (h : Old O) (a : Cuff.Box (space O)) (c : Size) (w : Width)
lemma cap_compact (k : IsCompact Oᶜ) : IsCompact (capOpen c w h)ᶜ :=
  compact_step (scene h) h.op (straight h).1 (compact_oldSlit k) (lift c w)
lemma cut_compact (k : IsCompact Oᶜ) : IsCompact (saddleOpen c w a)ᶜ := by
  have n : IsCompact (space O)ᶜ :=
    (compact_oldSlit k).of_isClosed_subset a.op.isClosed_compl
      (fun _ hx v => hx ⟨v.1,.inl v.2⟩)
  have u : IsCompact a.Zᶜ := by
    change IsCompact (space O ∩ (a.q '' Cuff.tile)ᶜ)ᶜ
    rw [compl_inter,compl_compl]
    exact n.union (Cuff.compact.image a.emb.continuous)
  have f : IsOpen Cuff.slab :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  exact compact_step a.step a.op (a.opened.union (a.emb.isOpenMap _ f)) u (changeBand c w a)

def window (S : Set W) (a b : ℝ) := {p : W | p.2 ∈ Icc a b ∧ p ∉ S}
variable {S : Set W} {l r v : ℝ}
lemma append (x : IsCompact (window S l v)) (y : IsCompact (window S v r))
    (p : l ≤ v) (q : v ≤ r) : IsCompact (window S l r) := by
  have e : window S l r = window S l v ∪ window S v r := by
    ext z
    simp only [window,mem_setOf_eq,mem_Icc,mem_union]
    constructor
    · rintro ⟨⟨b,g⟩,j⟩
      exact (le_total z.2 v).imp (fun t => ⟨⟨b,t⟩,j⟩) (fun t => ⟨⟨t,g⟩,j⟩)
    rintro (⟨⟨b,g⟩,j⟩|⟨⟨b,g⟩,j⟩)
    · exact ⟨⟨b,g.trans q⟩,j⟩
    exact ⟨⟨p.trans b,g⟩,j⟩
  rw [e]
  exact x.union y

lemma part {U : Set P} (k : IsCompact Uᶜ) (d : ℝ)
    (e : ∀ x (t : I), (x,d+(t:ℝ)) ∈ S ↔ (x,t) ∈ U) :
    IsCompact (window S d (d+1)) := by
  have g : window S d (d+1) = stamp d '' Uᶜ := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨⟨u,v⟩,n⟩
      let q : I := ⟨t-d,sub_nonneg.mpr u,by dsimp at v;linarith⟩
      have f : d+(q:ℝ) = t := by change d+(t-d) = t;ring
      have r := e x q
      rw [f] at r
      exact ⟨(x,q),fun b => n (r.mpr b),Prod.ext rfl f⟩
    rintro ⟨⟨x,s⟩,n,hs⟩
    rw [←hs]
    exact ⟨⟨le_add_of_nonneg_right s.2.1,add_le_add_left s.2.2 _⟩,fun b => n ((e x s).mp b)⟩
  rw [g]
  exact k.image (stamp_emb d).continuous

lemma constant_part {U : Set E} (k : IsCompact Uᶜ)
    (e : ∀ x t, t ∈ Icc l r → ((x,t) ∈ S ↔ x ∈ U)) :
    IsCompact (window S l r) := by
  have j : window S l r = Uᶜ ×ˢ Icc l r := by
    ext ⟨x,t⟩
    exact ⟨fun b => ⟨fun k => b.2 ((e x t b.1).mpr k),b.1⟩,
      fun b => ⟨b.2,fun k => b.1 ((e x t b.2).mp k)⟩⟩
  rw [j]
  exact k.prod isCompact_Icc

lemma compact_end {U : Set P} {K : Set E} (k : IsCompact Uᶜ)
    (e : ∀ r, (r,1) ∈ U ↔ r ∈ K) : IsCompact Kᶜ := by
  have j : Kᶜ = Prod.fst '' (Uᶜ ∩ {q : P | q.2 = 1}) := by
    ext x
    constructor
    · exact fun h => ⟨(x,1),⟨fun u => h ((e x).mp u),rfl⟩,rfl⟩
    rintro ⟨⟨x,t⟩,⟨u,v⟩,rfl⟩
    change t = 1 at v
    subst t
    exact fun h => u ((e x).mpr h)
  rw [j]
  exact (k.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

end BK.Geo.Round
