import Kernels.SpeculativeTree.FinePhasePrior
import Kernels.SpeculativeTree.FinePhaseFetch
import Kernels.SpeculativeTree.PhaseState

/-! # Later CTA barriers have larger instruction labels

This remains true if any preceding load returned an arbitrary value.
All branches between adjacent CTA arrivals stay inside the interval
certified by the label of the last arrival. -/

namespace Lachesis.SpeculativeTree.History
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls) (ht : t.1.val%3 = 2)
  {i j pc pc' m m' : Nat} {v v' : Told} {e : H.E} {k y}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem zone_checked :
    (List.range 680).all (fun q => (Phase.zone q).all (fun p => decide (p < q))) := by
  decide +kernel

private theorem zone_lt {p q : Nat} (h : p ∈ Phase.zone q) (hi : q ≤ 679) : p < q := by
  have checked := List.all_eq_true.mp zone_checked q (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp checked _ h)

theorem prior_offer (he : H.X.ev e = .own t (t,j) k y)
    (r : (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v))
    (lt : i < j) :
    ∃ a, H.X.ev a = .own t (t,i) 0 (.meet ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins) :=
  H.earlier he (.inl lt) (j:=0) (by rw [ownAt,r]; rfl)

include ht

private theorem adjacent (he : H.X.ev e = .own t (t,j) k y)
    (r : (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v))
    (s : (H.runs t)[j]? = some (Dispatch.Bar.arrival (S.prog.env t) pc' m' v'))
    (lt : i < j) (eq : H.barIndex t j = H.barIndex t i + 1) : pc < pc' := by
  obtain ⟨state,_,⟨_,hi,_⟩,gate,next⟩ := Phase.state_at H ht he r lt eq s
  have code := (H.final_text (t:=t) ht).code (pc:=state.pc) (Nat.blt_eq.mpr (by omega))
  obtain ⟨g,op,line⟩ : ∃ g op, finalText.line state.pc = (g,op) := ⟨_,_,rfl⟩
  rw [line] at code
  exact (zone_lt gate hi).trans_eq (Phase.arrived H code next).2

theorem barrier_lt (he : H.X.ev e = .own t (t,j) k y)
    (r : (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v))
    (s : (H.runs t)[j]? = some (Dispatch.Bar.arrival (S.prog.env t) pc' m' v'))
    (lt : i < j) : pc < pc' := by
  induction j using Nat.strong_induction_on generalizing e k y pc' m' v' with
  | ind j ih =>
    have first := H.barIndex_lt t ⟨pc,m,v,r⟩ lt
    by_cases eq : H.barIndex t j = H.barIndex t i + 1
    · exact H.adjacent ht he r s lt eq
    obtain ⟨d,hd,⟨q,a,w,b⟩,tag⟩ := H.barIndex_before t
      (show H.barIndex t j-1 < H.barIndex t j by omega)
    have id_ : i < d := by
      by_contra! h
      have := H.barIndex_mono t h
      omega
    obtain ⟨f,hf⟩ := H.prior_offer he b hd
    exact (ih d hd hf b id_).trans (H.adjacent ht he b s hd (by omega))

end Lachesis.SpeculativeTree.History

namespace Lachesis.SpeculativeTree.Fine
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t u : S.Thread}
  {H : History S programs n calls} {P : Plans H} {p i phase : Nat}
  {e : H.E} {k y}

/-- The barrier preceding the next write has reached at least the
known site of ordinal p, even if later barriers have no plan. -/
theorem Before.previous (b : Before P t phase) (hu : u.1.val%3 = 2) (hk : u.1 = t.1)
    (he : H.X.ev e = .own u (u,i) k y) (hp : p < phase) (lt : p < H.barIndex u i) :
    ∃ j pc m v, (H.runs u)[j]? = some (Dispatch.Bar.arrival (S.prog.env u) pc m v) ∧
      j < i ∧ H.barIndex u i = H.barIndex u j+1 ∧
      barrierSite (calls (u.1.val/3)) u.2.1.val p ≤ pc := by
  obtain ⟨j,hj,⟨pc,m,v,r⟩,tag⟩ := H.barIndex_before u
    (show H.barIndex u i-1 < H.barIndex u i by omega)
  obtain ⟨a,ha⟩ := H.prior_offer he r hj
  refine ⟨j,pc,m,v,r,hj,by omega,?_⟩
  by_cases eq : H.barIndex u j = p
  · have cut := b hu hk ha (eq.trans_lt hp) (.inl ⟨pc,m,v,r⟩)
    exact (((P.atThread u hu).barrierPC hu cut r).trans (by rw [eq])).symm.le
  obtain ⟨z,lt',⟨q,l,w,s⟩,num⟩ := H.barIndex_before u (show p < H.barIndex u j by omega)
  obtain ⟨f,hf⟩ := H.prior_offer ha s lt'
  have cut := b hu hk hf (num.trans_lt hp) (.inl ⟨q,l,w,s⟩)
  have low := (P.atThread u hu).barrierPC hu cut s
  rw [num] at low
  exact low.symm.le.trans (H.barrier_lt hu ha s r lt').le

end Lachesis.SpeculativeTree.Fine
