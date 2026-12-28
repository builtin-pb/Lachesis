import Kernels.SpeculativeTree.FinePhaseWindows

/-! # Ordinary shared reads in a planned record -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
open FinalShared (bytes dynName)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {x : Batch}
  {i y m v : Nat} {r : Record} {a : Access Location Empty .thread}

open private heap from Kernels.SpeculativeTree.ChunkStorage in
theorem Answer.shared_or_min {op} {fp : List Location}
    (ans : Answer x t y m fp v) (loc : Chunk.LocalByte ⟨fp,op⟩) :
    Fetch x t y m fp v ∨
      (fp = bytes t dynName 2048 ∧ 1 < m ∧ (∀ c, crossing x t.2.1.val = some c → 8 < m)) := by
  cases ans with
  | shared h => exact .inl h
  | minimum h h' => exact .inr ⟨rfl,by omega,h'⟩
  | argument => simp [Chunk.LocalByte,paramBytes] at loc
  | _ => exact (heap loc).elim

theorem Follow.read (Q : Follow H t) (ht : t.1.val%3 = 2) (hi : i ≤ Q.lane.cut)
    (hr : (i,r) ∈ (Q.d.plan (calls (t.1.val/3)) t).events)
    (ha : Ev.acc a ∈ r.own.flatten) (locality : Chunk.LocalByte a)
    (rd : a.op.reads) (nw : ¬a.op.writes) :
    let x := calls (t.1.val/3)
    ∃ v, a.op = .read .weak .ret (.num v) ∧
      (Fetch x t Q.d.y (H.barIndex t i) a.fp v ∨
        (a.fp = bytes t dynName 2048 ∧ 1 < H.barIndex t i ∧
          (∀ c, crossing x t.2.1.val = some c → 8 < H.barIndex t i))) := by
  obtain ⟨_,_,v,eq,h⟩ := Q.inputs ht hr hi ha ⟨rd,nw,.inl locality⟩
  exact ⟨v,eq,h.shared_or_min locality⟩

end Lachesis.SpeculativeTree.Fine
