import Kernels.SpeculativeTree.CoarseStageTrace
import Kernels.SpeculativeTree.FinalSharedLoad
import Kernels.SpeculativeTree.LoopCore

/-! # The grid wait and the three metadata words, PCs 8–27 -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
open Chunk (row path)

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow)

def common (x : Batch) (t : S.Thread) : Regs :=
  (9,x.chunks)::(14,t.2.1.val)::regs x t

def copyRegs (x : Batch) (t : S.Thread) : Regs :=
  (6,x.size)::(11,x.ptr .valid)::(12,x.ptr .sums)::common x t

theorem wide {v : Nat} (w : Nat) (hv : v < 2^32) (hw : w < 2^32) :
    (AluOp.mulWide 32 false).apply [v,w] = w*v := by rw [a_wide hv hw,Nat.mul_comm]

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H ht ok in
theorem metadata (start : T.state 0 = (S.prog.env t).start)
    (ha : (path (calls (t.1.val/3)) t.2.1.val).accepted.length < 2^32) :
    let x := calls (t.1.val/3)
    T.Walk 0 30 (if t.2.2.val < x.chunks then 28 else 145) 0
      (copyRegs x t) (opened x t) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let u := t.2.2.val
  let r := row x b
  let a := (path x b).accepted.length
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hb' := hb.trans_le hx.sizes.2.1
  obtain ⟨rank,hrank⟩ := (hx.trees _ hb).acyclic
  have hg : (path x b).stop < x.nodes := (walk_stop hrank hx.sizes.2.2.1).1
  have hr : r < x.rows := Batch.row_lt hb hg
  have hr' : r < 2^64 := hr.trans_le (hx.batch.2.trans (by decide))
  have he : r*x.vocab < 2^64 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hr.le) (hx.rows32.trans_lt (by decide))
  have hm := hx.width.2.2
  have i0 : 3*b < x.length .metadata := by change _ < 3*1024; omega
  have i1 : 3*b+1 < x.length .metadata := by change _ < 3*1024; omega
  have i2 : 3*b+2 < x.length .metadata := by change _ < 3*1024; omega
  have a0 := H.addr_lt64 t .metadata (3*b) i0
  have a1 := H.addr_lt64 t .metadata (3*b+1) i1
  have a2 := H.addr_lt64 t .metadata (3*b+2) i2
  have P := H.final_entry (t:=t) (T:=T) start ok.params ht
  rw [History.entryStep,ite_eq_right (by omega)] at P
  have P := P.alu (ns:=[x.ptr .valid]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[x.ptr .sums]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[x.ptr .metadata]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.one (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have P := P.alu (ns:=[b]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[u]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[b,3]) (w:=3*b) h rfl rfl rfl rfl rfl (by rw [a_mul]; omega)
  have P := P.alu (ns:=[3*b,8]) h rfl rfl rfl rfl rfl (wide 8 (by omega) (by decide))
  have P := P.alu (ns:=[x.ptr .metadata,8*(3*b)]) (w:=x.addr .metadata (3*b)) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt a0)
  have P := H.load (t:=t) (a:=.metadata) (i:=3*b) (v:=r*x.vocab) P h rfl rfl
    (Loop.disp rfl a0) i0 he ok.head
  have P := P.alu (ns:=[3*b,1]) (w:=3*b+1) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[3*b+1,8]) h rfl rfl rfl rfl rfl (wide 8 (by omega) (by decide))
  have P := P.alu (ns:=[x.ptr .metadata,8*(3*b+1)]) (w:=x.addr .metadata (3*b+1)) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt a1)
  have P := FinalShared.metadata H (t:=t) (i:=3*b+1) (v:=a) P h rfl rfl
    (Loop.disp rfl a1) i1 ha ok.count
  have P := P.alu (ns:=[3*b,2]) (w:=3*b+2) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[3*b+2,8]) h rfl rfl rfl rfl rfl (wide 8 (by omega) (by decide))
  have P := P.alu (ns:=[x.ptr .metadata,8*(3*b+2)]) (w:=x.addr .metadata (3*b+2)) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt a2)
  have P := H.load (t:=t) (a:=.metadata) (i:=3*b+2) (v:=r) P h rfl rfl
    (Loop.disp rfl a2) i2 hr' ok.tail
  have P := P.alu (ns:=[u,x.chunks]) (w:=ind (x.chunks ≤ u)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)])
  have P := P.branch (w:=ind (x.chunks ≤ u)) h rfl rfl rfl
  have Q := P.keep (copyRegs x t) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  simp only [ind_eq,not_le,List.append_assoc,List.cons_append,List.nil_append] at Q
  exact Q

end Lachesis.SpeculativeTree.CoarseStage
