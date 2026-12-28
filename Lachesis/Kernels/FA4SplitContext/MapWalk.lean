import Kernels.FA4SplitContext.MapStep
import Kernels.FA4SplitContext.PArithmetic

/-! # The elected W14 editor, PC 999–1011 -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {c : FA4SplitContext.Call} {p f a : Launched}

def replacements (ls : List L) (c : FA4SplitContext.Call) (k : KLaunch) (b : Nat) :=
  [edit 999 ls c k b .address,edit 1000 ls c k b (.dim 0),
   edit 1002 ls c k b (.dim 1),edit 1003 ls c k b (.stride 0),
   edit 1004 ls c k b (.dim 2),edit 1005 ls c k b (.stride 1),
   edit 1007 ls c k b (.dim 3),edit 1009 ls c k b (.stride 2),
   edit 1010 ls c k b (.dim 4),edit 1011 ls c k b (.stride 3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem edit_sequence (H : Host c p f a) (text : OfText e forward.line 5309 0)
    {n m b addr : Nat} {rs : Regs} {ls : List L} {tail : List (Entry L)}
    (mem : e.bytes (.sp .global) 128 128 addr = some ls) (len : ls.length = 128)
    (maps : e.mapOf = f.ℓ.mapOf) (hb : b < c.batch)
    (room : addr < 2^64) (base : rs.lookup 659 = some addr)
    (v : rs.lookup 12 = some (c.base .v)) (d0 : rs.lookup 10 = some 128)
    (d1 : rs.lookup 862 = some (c.k (b+1))) (s0 : rs.lookup 852 = some 8192)
    (d2 : rs.lookup 9 = some 16) (s1 : rs.lookup 853 = some 512)
    (next : Walk e n 1012 m ((872,0)::(871,1)::(870,max (c.k (b+1)) 1)::rs) tail) :
    Walk e (n+13) 999 m rs (replacements ls c f.ℓ b ++ tail) := by
  have hd : opd 0 rs (.disp 659 64 0) = some addr := by
    simp [opd,base,ofInt_nat room]
  have hi : c.k (b+1) < 2^31 :=
    ((H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2).trans_lt (by decide)
  have hm := max_one hi
  rw [max_comm] at hm
  refine replace (pc:=999) H text rfl rfl hd v mem len maps hb (by simp [edits]) ?_
  refine replace (pc:=1000) H text rfl rfl hd d0 mem len maps hb (by simp [edits]) ?_
  refine Go.alu (pc:=1001) text rfl rfl (by simp [vals,opd,d1]) rfl rfl hm ?_
  refine replace (pc:=1002) H text rfl rfl hd rfl mem len maps hb (by simp [edits]) ?_
  refine replace (pc:=1003) H text rfl rfl hd s0 mem len maps hb (by simp [edits]) ?_
  refine replace (pc:=1004) H text rfl rfl hd d2 mem len maps hb (by simp [edits]) ?_
  refine replace (pc:=1005) H text rfl rfl hd s1 mem len maps hb (by simp [edits]) ?_
  refine Go.alu (pc:=1006) text rfl rfl rfl rfl rfl rfl ?_
  refine replace (pc:=1007) H text rfl rfl hd rfl mem len maps hb (by simp [edits]) ?_
  refine Go.alu (pc:=1008) text rfl rfl rfl rfl rfl rfl ?_
  refine replace (pc:=1009) H text rfl rfl hd rfl mem len maps hb (by simp [edits]) ?_
  refine replace (pc:=1010) H text rfl rfl hd rfl mem len maps hb (by simp [edits]) ?_
  refine replace (pc:=1011) H text rfl rfl hd rfl mem len maps hb (by simp [edits]) ?_
  exact next

#print axioms edit_sequence
end Lachesis.FA4SplitContext.Tile
