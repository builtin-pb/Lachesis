import Kernels.SpeculativeTree.Entry

/-! # The walk's active threads

A CTA has 32 threads. Only the last CTA can send threads directly
to exit at PC 132. -/

namespace Lachesis.SpeculativeTree.History
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}

def request (t : S.Thread) := 32*t.2.1.val + t.2.2.val

def walkBranch (t : S.Thread) (x : Batch) : Regs :=
  [(23,ind (x.size ≤ request t)),(22,request t),(21,t.2.2.val),(20,32),
   (19,t.2.1.val),(18,x.ptr .path)] ++ walkLoaded t x

variable (H : History S programs n calls) {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}

include H
set_option maxHeartbeats 600000 in
theorem walk_branch (start : T.state 0 = (S.prog.env t).start)
    (ok : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v)))
    (ht : t.1.val%3 = 0) :
    T.Walk 0 (entryStep t + 22) (if request t < (calls (t.1.val/3)).size then 22 else 132)
      0 (walkBranch t (calls (t.1.val/3))) (walkEvents t) := by
  let x := calls (t.1.val/3)
  obtain ⟨hc,hu⟩ := (H.thread_lt t).1 ht
  have size := (H.inputs t.1).sizes.2.1
  have hb : request t < 2^32 := by unfold request; omega
  have hs : x.size < 2^32 := by unfold x; omega
  have h := H.walk_text (t:=t) ht
  have p := H.walk_entry (t:=t) (T:=T) start ok ht
  have p := p.alu (ns:=[x.ptr .path]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[t.2.1.val]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[32]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[t.2.2.val]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[t.2.1.val,32,t.2.2.val]) (w:=request t) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mul_comm]; exact Nat.mod_eq_of_lt hb)
  have p := p.alu (ns:=[request t,x.size]) (w:=ind (x.size ≤ request t)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hs])
  have p := p.branch (w:=ind (x.size ≤ request t)) h rfl rfl rfl
  simp only [ind_eq,not_le] at p
  exact p

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.walk_branch
