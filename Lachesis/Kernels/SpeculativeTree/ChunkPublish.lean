import Kernels.SpeculativeTree.ChunkShared

/-! # Only lane zero publishes to the warp's word -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

theorem laneSlot {u : Nat} (hu : u < 1024) :
    (AluOp.and 32).apply [u/8,124] = 4*(u/32) := by
  have offset : ∀ i < 128, (AluOp.and 32).apply [i,124] = 4*(i/4) := by decide
  rw [offset _ (by omega),Nat.div_div_eq_div_mul]

theorem nonzero {u : Nat} (hu : u < 1024) :
    (AluOp.setp .ne 32 false).apply [u,0] = ind (u ≠ 0) := by
  rw [a_ne,Nat.mod_eq_of_lt (show u < 2^32 by omega)]
  rfl

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t} {i j m pc : Nat} {b : Regs} {rs : List (Nat × Record)}

def publish (t : S.Thread) (j v : Nat) : List (Nat × Record) :=
  if t.2.2.val%32 = 0 then [(j,stored (S:=S) t v)] else []

include H ht

theorem publish_word (p : T.Walk i j pc m b rs) {v flag src : Nat}
    (hp : Nat.blt (pc+1) 293 = true)
    (hc : chunkText.line pc = (some (flag,true),.bra (pc+2)))
    (hc' : chunkText.line (pc+1) =
      (none,.st .weak (.sp .shared) 4 (.disp 104 32 32) [.reg src]))
    (hf : b.lookup flag = some (ind (t.2.2.val%32 ≠ 0)))
    (hs : b.lookup 104 = some (1024+4*(t.2.2.val/32)))
    (hv : vals 0 b [.reg src] = some [v]) :
    T.Walk i (j+1+leaderCost t.2.2.val) (pc+2) m b (rs ++ publish t (j+1) v) := by
  have h := H.chunk_text (t:=t) ht
  have q := p.branch h (Nat.blt_eq.mpr (Nat.lt_of_succ_lt (Nat.blt_eq.mp hp))) hc hf
  simp only [ind_eq,not_not] at q
  unfold leaderCost publish
  split
  next hl =>
    rw [ite_eq_left hl] at q
    have hu := ((H.thread_lt t).2.1 ht).2
    have had : opd 0 b (.disp 104 32 32) = some (1024+(32+4*(t.2.2.val/32))) := by
      rw [opd,hs]
      exact congrArg some (ofInt_add (by omega) (by omega))
    exact q.put h hp hc' had hv (shared_store H ht)
  next hn =>
    rw [ite_eq_right hn] at q
    rw [List.append_nil]
    exact q

end Lachesis.SpeculativeTree.Chunk
