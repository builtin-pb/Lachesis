import Kernels.SpeculativeTree.ChunkPermit

/-! # Grid wait and the vector's starting token -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)
  {permit : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 permit)}

def headEvents (t : S.Thread) : List (Nat × Record) :=
  History.entryEvents t 0 8 ++ [(11,⟨[[.asyncWait .grid]],[]⟩)]

def location (x : Batch) (t : S.Thread) : Regs :=
  [(3,t.2.2.val%32),(4,x.chunks),(8,x.ptr .sums),(9,x.ptr .valid),
   (10,x.size),(14,chunk x t),(15,batch x t),(16,t.2.2.val)]

def inputs (x : Batch) (t : S.Thread) : Regs :=
  [(12,x.vocab),(19,base (chunk x t) t.2.2.val)] ++ location x t

def empty (x : Batch) (t : S.Thread) : Regs :=
  [(5,x.ptr .target),(6,x.ptr .draft),(11,x.depth),(13,x.ptr .metadata),(21,0),(26,0),
   (27,0),(28,0),(22,0),(23,0),(24,0),(25,0)] ++ inputs x t

private theorem joined {c u : Nat} (hu : u < 1024) (lt : base c u < 2^32) :
    (AluOp.or 32).apply [4096*c,4*u] = base c u := by
  have h : 4*u < 2^12 := by omega
  change (2^12*c ||| 4*u) % 2^32 = _
  rw [← Nat.two_pow_add_eq_or_of_lt h]
  exact Nat.mod_eq_of_lt lt

include H ht

theorem vector_start (start : T.state 0 = (S.prog.env t).start)
    (args : ∀ p v, permit (argumentRead (S:=S) t.1 p 0 p.size (.num v))) :
    let x := calls (t.1.val/3)
    T.Walk 0 28 (if base (chunk x t) t.2.2.val < x.vocab then 26 else 43)
      0 (empty x t) (headEvents t) := by
  intro x
  have h := H.chunk_text (t:=t) ht
  obtain ⟨hb,hc,hu⟩ := bounds H ht
  let c := chunk x t
  let b := batch x t
  let u := t.2.2.val
  let z := base c u
  have hz : base c u < 2^32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 3)
    ((H.inputs t.1).vector_lt hc hu).1
  have hv : x.vocab < 2^32 := (H.inputs t.1).chunks.2.2.2.trans_lt (by decide)
  have p := H.chunk_entry (t:=t) (T:=T) start args ht
  rw [show History.entryStep t = 2 by unfold History.entryStep; split <;> omega] at p
  have p := p.alu (ns:=[x.ptr .metadata]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.one (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.alu (ns:=[c]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[b]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[u]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[c,12]) (w:=4096*c) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=4096) rfl,Nat.mul_comm,Nat.mod_eq_of_lt (by unfold base at hz;omega)])
  have p := p.alu (ns:=[u,2]) (w:=4*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=4) rfl,Nat.mul_comm,Nat.mod_eq_of_lt (by unfold base at hz;omega)])
  have p := p.alu (ns:=[4096*c,4*u]) h rfl rfl rfl rfl rfl (joined hu hz)
  have p := p.alu (ns:=[z,x.vocab]) (w:=ind (x.vocab ≤ z)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (show z < 2^32 from hz),Nat.mod_eq_of_lt hv])
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[0]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.branch (w:=ind (x.vocab ≤ z)) h rfl rfl rfl
  simp only [ind_eq,not_le] at p
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Chunk
