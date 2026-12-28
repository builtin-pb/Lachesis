import Kernels.SpeculativeTree.WalkAligned

/-! # The footprint of a walk write follows from confinement alone -/
namespace Lachesis.SpeculativeTree
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}

private theorem confined_word {r : Record} {x : Batch} {k j : Nat} {ls : List Location} {op : Op Empty .thread}
    (h : r = ⟨[],[]⟩ ∨ Confined (S:=S) x t r)
    (hv : (r.own[k]?).bind (·[j]?) = some (.acc ⟨ls,op⟩)) (hw : op.writes) :
    ∃ a i, a ∈ [Tensor.path,.predict,.draft,.metadata,.count] ∧ i < x.length a ∧
      ls = arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width := by
  rcases h with rfl|h
  · simp at hv
  cases h <;> cases k <;> cases j <;> simp [wordWrite,startWait] at hv
  · obtain ⟨rfl,rfl⟩ := hv; contradiction
  · obtain ⟨rfl,rfl⟩ := hv; exact ⟨_,_,by assumption,by assumption,rfl⟩

namespace History
variable (H : History S programs n calls)

theorem walk_write (ht : t.1.val%3 = 0)
    {e : H.E} {q k op ls} (he : H.X.ev e = .own t q k (.acc ⟨ls,op⟩)) (hw : op.writes) :
    let x := calls (t.1.val/3)
    ∃ a i, a ∈ [Tensor.path,.predict,.draft,.metadata,.count] ∧ i < x.length a ∧
      ls = arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) a.width := by
  obtain ⟨i,_,rfl,_⟩ := H.own he
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  have ha := P.walk_aligned ht Dispatch.checks_none P.agrees_none
  obtain ⟨j,hj⟩ := P.own ha he
  have hb := Loose.bounded H ht (T:=P.toTrack) P.start i
    (fun m hm => P.running m (hm.trans_lt (ha.seen he)))
  exact confined_word hb hj hw
end History
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.walk_write
