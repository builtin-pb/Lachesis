import Kernels.FA4SplitContext.CombineScript
import Kernels.FA4SplitContext.CombineLog
import Kernels.FA4SplitContext.PrepareStores

/-! # Exactly one initialized log word per thread

A live block reaches C216 with the scheduler's d. End both paths at
C235 with identical registers. On the copy path the global read exists
only under s < d. On the other path we write the bits of minus infinity
directly into that same shared location.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open FA4Causal (negInf)

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {c : Call} {p f a : Launched} {b t sh d start : Nat}

/-- Live registers at C235. start is the flattened row number of warp zero. -/
def before_vectors (c : Call) (b t sh d start : Nat) : Regs :=
  [(27,t),(25,sh),(118,start),(119,0),(151,c.nq b),(149,c.q b),(152,16*c.nq b),
   (3,128),(5,2048),(7,c.base .part),(13,c.queries),(14,16),(146,d),(4,2048*c.queries),
   (17,c.queries),(18,16),(16,c.queries),(19,c.base .lse),(12,2048),(11,128),(15,c.base .out)]

def before_logs (c : Call) (b t sh d start : Nat) : Regs :=
  (156,t/8)::(162,start+t%8)::(9,16*c.queries)::(8,c.queries)::(10,c.base .logs)::
    (161,sh+4*slot t)::before_vectors c b t sh d start

def logs (s d : Nat) (src dst : List L) : Entry L :=
  if s < d then transfer 182 src dst else write 184 dst negInf

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8000 in
theorem log_stage (H : Host c p f a) (ha : p.ℓ.Admits p.d)
    (code : OfText e combine.line 567 W) {src dst : List L}
    (hb : b < c.batch) (ht : t < 256) (cap : d ≤ c.splits)
    (span : start+7 < 16*c.nq b) (room : sh+17536 ≤ 2^32)
    (read : t/8 < d → let u := start+t%8
      e.bytes (.sp .global) 4 4 (c.base .logs +
        4*c.logIndex (c.q b + u%c.nq b) (u/c.nq b) (t/8)) = some src)
    (writeAt : e.bytes (.sp .shared) 4 4 (sh+4*slot t) = some dst)
    (next : Walk e n 186 m (before_vectors c b t sh d start) tail) :
    Walk e (n+16) 169 m (before_logs c b t sh d start) (logs (t/8) d src dst :: commit 185 :: tail) := by
  have hd := cap.trans H.splits_bounds.2
  have hr : sh+4*slot t < 2^32 := by have := slot_lt ht; omega
  have last : Walk e (n+1) 185 m (before_vectors c b t sh d start) (commit 185 :: tail) :=
    close_group code rfl rfl next
  refine log_choice (n:=n+14) (s:=t/8) code (by omega) hd rfl rfl ?_ ?_
  · intro live
    rw [logs,if_pos live]
    let u := start+t%8
    have hu : u < 16*c.nq b := by unfold u; omega
    have pos := (H.nq_bounds hb).1
    have hh : u/c.nq b < 16 := (Nat.div_lt_iff_lt_mul pos).mpr hu
    have hi := Nat.mod_lt u pos
    have row : c.q b + u%c.nq b < c.queries := by
      have end_ : c.q (b+1) ≤ c.queries := (H.prefix_mono hb le_rfl).1
      unfold Call.nq at hi ⊢
      omega
    have bound := Call.logIndex_bound row hh (live.trans_le cap)
    have fit := Prepare.fits H ha (b:=c.logIndex (c.q b+u%c.nq b) (u/c.nq b) (t/8)) .logs
      (by omega)
    have mem := read live
    dsimp only at mem
    rw [← log_address c b (u%c.nq b) (u/c.nq b) (t/8)] at fit mem
    refine log_copy (s:=t/8) (pitch:=16*c.queries) (stride:=c.queries)
      (base:=c.base .logs) (start:=c.q b) (sh:=sh+4*slot t) code (by omega)
      pos (H.nq_bounds hb).2 hu rfl rfl rfl rfl rfl rfl rfl rfl fit hr mem writeAt ?_
    intro v
    refine ⟨some (transfer 182 src dst),_,⟨rfl,⟨v,rfl⟩,trivial,rfl⟩,Go.sel ?_ last⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · intro pad
    rw [logs,if_neg (not_lt.mpr pad)]
    refine Go.mono (n:=n+2) ?_ (by omega)
    refine put (pc:=184) code rfl rfl (address (x:=sh+4*slot t) rfl (Int.add_zero _) hr)
      rfl writeAt (Go.sel ?_ last)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
