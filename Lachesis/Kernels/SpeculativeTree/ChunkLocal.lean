import Kernels.SpeculativeTree.ChunkLoad
import Kernels.SpeculativeTree.ChunkLane

/-! # A chunk lane forms the weights, positive weights and candidate indices -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t}

def off (x : Batch) (t : S.Thread) := base (chunk x t) t.2.2.val
def pair (x : Batch) (t : S.Thread) := balanced (weights x (batch x t)) 2 (off x t)

def tagged (x : Batch) (t : S.Thread) : Regs :=
  let r := weights x (batch x t)
  let z := off x t
  [(55,key r z),(61,key r (z+1)),(67,key r (z+2)),(73,key r (z+3))] ++ location x t

def copied (x : Batch) (t : S.Thread) : Regs :=
  let r := weights x (batch x t)
  let z := off x t
  [(53,r z),(57,r (z+1)),(63,r (z+2)),(69,r (z+3))] ++ tagged x t

def clamped (x : Batch) (t : S.Thread) : Regs :=
  let r := weights x (batch x t)
  let z := off x t
  [(45,r z),(47,r (z+1)),(49,r (z+2)),(51,r (z+3))] ++ copied x t

include H ht

private theorem diff (i : Nat) (hi : i < 4) :
    let x := calls (t.1.val/3)
    fp (.pick true false 2) (fp .sub (inputWord x t .target i) (inputWord x t .draft i)) 0 =
      weights x (batch x t) (off x t+i) := by
  intro x
  obtain ⟨_,hc,hu⟩ := bounds H ht
  by_cases hv : off x t < x.vocab
  · have hl : off x t+3 < x.vocab := ((H.inputs t.1).vector_lt hc hu).2 hv
    unfold off at hv
    simp only [inputWord,ite_eq_left hv]
    exact residual_word (by change off x t+i < x.vocab; omega) _
  · have hl : ¬off x t+i < x.vocab := by omega
    unfold off at hv
    simp only [inputWord,ite_eq_right hv,weights,residual,ite_eq_right hl]
    rfl

set_option maxHeartbeats 1400000 in
theorem local_words (start : T.state 0 = (S.prog.env t).start) :
    let x := calls (t.1.val/3)
    T.Walk 0 (at43 x t + 31) 74 0 (clamped x t) (headEvents t ++ vectorEvents x t) := by
  intro x
  let z := off x t
  let r := weights x (batch x t)
  have hr : ∀ i, r i ≤ 0x7f800000 := residual_le _ _ _
  have h := H.chunk_text (t:=t) ht
  obtain ⟨_,hc,hu⟩ := bounds H ht
  have hv : x.vocab < 2^32 := (H.inputs t.1).chunks.2.2.2.trans_lt (by decide)
  have hz (i : Nat) (hi : i < 4) : z+i < 2^32 := by
    have hl : z+3 < 2^32 := ((H.inputs t.1).vector_lt hc hu).1
    omega
  have cmp (i : Nat) (hi : i < 4) :
      (AluOp.setp .lt 32 false).apply [z+i,x.vocab] = ind (z+i < x.vocab) := by
    rw [a_ltu,Nat.mod_eq_of_lt (hz _ hi),Nat.mod_eq_of_lt hv]
  have p := vector_load H ht (T:=T) start
  have p := p.alu (ns:=[z,x.vocab]) h rfl rfl rfl rfl rfl (cmp 0 (by decide))
  obtain ⟨_,p⟩ := difference p h rfl rfl rfl rfl (diff H ht 0 (by decide))
  obtain ⟨_,p⟩ := difference p h rfl rfl rfl rfl (diff H ht 1 (by decide))
  obtain ⟨_,p⟩ := difference p h rfl rfl rfl rfl (diff H ht 2 (by decide))
  obtain ⟨_,p⟩ := difference p h rfl rfl rfl rfl (diff H ht 3 (by decide))
  have p := p.alu (ns:=[r (z+0),0]) h rfl rfl rfl rfl rfl (positive _)
  have p := p.alu (ns:=[r z,0,ind (below 0 (r z))]) h rfl rfl rfl rfl rfl (keep_positive (hr z))
  have p := p.alu (ns:=[z+0,2^32-1,ind (z+0 < x.vocab)]) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have p := p.alu (ns:=[if z+0 < x.vocab then z+0 else 2^32-1,2^32-1,
    ind (below 0 (r (z+0)))]) h rfl rfl rfl rfl rfl (tag x (batch x t) (z+0))
  have p := p.alu (ns:=[r (z+1),0]) h rfl rfl rfl rfl rfl (positive _)
  have p := pick_again p h rfl rfl rfl (hr (z+1))
  have p := p.alu (ns:=[z,1]) (w:=z+1) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (hz 1 (by decide))])
  have p := p.alu (ns:=[z+1,x.vocab]) h rfl rfl rfl rfl rfl (cmp 1 (by decide))
  have p := p.alu (ns:=[z+1,2^32-1,ind (z+1 < x.vocab)]) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have p := p.alu (ns:=[if z+1 < x.vocab then z+1 else 2^32-1,2^32-1,
    ind (below 0 (r (z+1)))]) h rfl rfl rfl rfl rfl (tag x (batch x t) (z+1))
  have p := p.alu (ns:=[r (z+2),0]) h rfl rfl rfl rfl rfl (positive _)
  have p := pick_again p h rfl rfl rfl (hr (z+2))
  have p := p.alu (ns:=[z,2]) (w:=z+2) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (hz 2 (by decide))])
  have p := p.alu (ns:=[z+2,x.vocab]) h rfl rfl rfl rfl rfl (cmp 2 (by decide))
  have p := p.alu (ns:=[z+2,2^32-1,ind (z+2 < x.vocab)]) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have p := p.alu (ns:=[if z+2 < x.vocab then z+2 else 2^32-1,2^32-1,
    ind (below 0 (r (z+2)))]) h rfl rfl rfl rfl rfl (tag x (batch x t) (z+2))
  have p := p.alu (ns:=[r (z+3),0]) h rfl rfl rfl rfl rfl (positive _)
  have p := pick_again p h rfl rfl rfl (hr (z+3))
  have p := p.alu (ns:=[z,3]) (w:=z+3) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (hz 3 (by decide))])
  have p := p.alu (ns:=[z+3,x.vocab]) h rfl rfl rfl rfl rfl (cmp 3 (by decide))
  have p := p.alu (ns:=[z+3,2^32-1,ind (z+3 < x.vocab)]) h rfl rfl rfl rfl rfl (a_sel_ind _ _)
  have p := p.alu (ns:=[if z+3 < x.vocab then z+3 else 2^32-1,2^32-1,
    ind (below 0 (r (z+3)))]) h rfl rfl rfl rfl rfl (tag x (batch x t) (z+3))
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Chunk
