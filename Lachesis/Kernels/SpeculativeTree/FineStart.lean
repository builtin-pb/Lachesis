import Kernels.SpeculativeTree.CoarseStageBits
import Kernels.SpeculativeTree.FinalSharedAccess
import Kernels.SpeculativeTree.FinalSharedLoad

/-! # PC 292–307. The sentinel jumps straight to the final barrier.
Only a valid chunk index can reach the vector address calculation. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base row path arrayIndex token tokens weights fourRead)
open FinalShared (dynName scalarName read write)
open CoarseStage (best pref scaled crossing limit)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j k m c : Nat} {x : Batch}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def lastRegs (x : Batch) (t : S.Thread) : Regs :=
  [(8,x.vocab),(10,x.rows),(15,t.2.2.val),(27,row x t.2.1.val)]

def selected (x : Batch) (t : S.Thread) (c : Nat) : Regs :=
  [(221,c),(223,0),(224,0),(225,0),(226,0)] ++ CoarseStage.regs x t

def at308 (x : Batch) (t : S.Thread) (c : Nat) : Regs :=
  let u := t.2.2.val
  [(227,4096*c),(228,4*u),(229,base c u),(231,0),(232,0),(233,0),(234,0)] ++
    selected x t c

def opening (x : Batch) (t : S.Thread) (j : Nat) :=
  [(j,read (S:=S) t (scalarName 2) 0 (.num ((crossing x t.2.1.val).getD (2^32-1))))]

include H in
theorem start (ht : t.1.val%3 = 2)
    (ok : ∀ y, allow (read (S:=S) t (scalarName 2) 0 y) ↔
      y = .num ((crossing (calls (t.1.val/3)) t.2.1.val).getD (2^32-1)))
    (P : T.Walk j j 292 2 (CoarseStage.regs (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    match crossing x t.2.1.val with
    | none => T.Walk j (j+7) 661 2 (lastRegs x t) (opening x t j)
    | some c => T.Walk j (j+7) 299 2 (selected x t c) (opening x t j) := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let v := (crossing x b).getD (2^32-1)
  have h := H.final_text (t:=t) ht
  have hn : x.chunks ≤ 512 := (H.inputs t.1).chunks.2.1
  have hv : v < 2^32 ∧ (AluOp.setp .lt 32 true).apply [v,0] = ind (crossing x b = none) := by
    unfold v
    cases he : crossing x b with
    | none => exact ⟨by decide,rfl⟩
    | some i =>
      have hi := CoarseStage.crossing_lt he
      rw [Option.getD_some,a_lts,ind_zero (by unfold toInt; split <;> split <;> omega)]
      exact ⟨by omega,rfl⟩
  have P := FinalShared.load P h rfl rfl rfl
    (FinalShared.scalar H ht (s:=2) (by decide)) hv.1 ok
  have P := P.alu (ns:=[v,0]) h rfl rfl rfl rfl rfl hv.2
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=ind (crossing x b = none)) h rfl rfl rfl
  change (match crossing x b with
    | none => T.Walk j (j+7) 661 2 (lastRegs x t) (opening x t j)
    | some c => T.Walk j (j+7) 299 2 (selected x t c) (opening x t j))
  cases he : crossing x b with
  | none =>
    rw [ind_one he,ite_eq_right (by decide : (1:Nat) ≠ 0)] at P
    exact P.keep _ ⟨rfl,rfl,rfl,rfl,trivial⟩
  | some i =>
    rw [ind_zero (by rw [he];simp),ite_eq_left rfl] at P
    have Q := P.keep (selected x t v) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [show v = i from by simp [v,he]] at Q
    unfold opening
    rw [show crossing x t.2.1.val = some i from he,Option.getD_some]
    exact Q

include H in
theorem address (ht : t.1.val%3 = 2) (hc : c < (calls (t.1.val/3)).chunks)
    (P : T.Walk j j 299 2 (selected (calls (t.1.val/3)) t c) []) :
    let x := calls (t.1.val/3)
    let u := t.2.2.val
    T.Walk j (j+9) (if base c u < x.vocab then 308 else 325) 2 (at308 x t c) [] := by
  let x := calls (t.1.val/3)
  let u := t.2.2.val
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have hx := H.inputs t.1
  have hv : x.vocab ≤ 2097152 := hx.chunks.2.2.2
  have hi : 4096*c + 4*u + 3 < 2^32 := (hx.vector_lt hc hu).1
  have P := P.alu (ns:=[c,12]) (w:=4096*c) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=4096) rfl]; omega)
  have P := P.alu (ns:=[u,2]) (w:=4*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=4) rfl]; omega)
  have P := P.alu (ns:=[4096*c,4*u]) (w:=base c u) h rfl rfl rfl rfl rfl (by
    change (2^12*c ||| 4*u) % 2^32 = 2^12*c + 4*u
    rw [← Nat.two_pow_add_eq_or_of_lt (by omega : 4*u < 2^12)]
    omega)
  have P := P.alu (ns:=[base c u,x.vocab]) (w:=ind (x.vocab ≤ base c u)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (show base c u < 2^32 by unfold base;omega),
      Nat.mod_eq_of_lt (show x.vocab < 2^32 by omega)])
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=ind (x.vocab ≤ base c u)) h rfl rfl rfl
  simp only [ind_eq,not_le] at P
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
