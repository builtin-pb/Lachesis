import Kernels.SpeculativeTree.ChunkRaw

/-! # The reduction leaves every component of the output address alone

An arbitrary response, even on a failed instruction, cannot target a
register feeding the three stores. Only a branch can skip an instruction,
and only a failed barrier can take the thread out of the reduction. -/

namespace Lachesis.SpeculativeTree.Chunk.Raw
open Front Flow

variable {S : Launches} {t : S.Thread} {s z : State} {r : Record} {i : Instr Reg}

def quiet (i : Instr Reg) : Bool :=
  allowed i && i.dsts.all (16 < ·) &&
    match i with
    | .bra k => decide (26 ≤ k ∧ k ≤ 274)
    | _ => decide (Sym.writes i = some i.dsts)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem reduced : ∀ k < 248, quiet (chunkText.line (26+k)).2 := by decide +kernel

private theorem silent (h : quiet i) :
    allowed i ∧ (∀ n ≤ 16, n ∉ i.dsts) ∧
      ((∃ k, i = .bra k ∧ 26 ≤ k ∧ k ≤ 274) ∨ Sym.writes i = some i.dsts) := by
  simp only [quiet,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun n hn hm => Nat.not_le_of_lt (h.1.2 n hm) hn,?_⟩
  have hc := h.2
  split at hc
  next => exact .inl ⟨_,rfl,of_decide_eq_true hc⟩
  next => exact .inr (of_decide_eq_true hc)

def reach (t : S.Thread) (z : State) : Prop :=
  (26 ≤ z.pc ∧ z.pc ≤ 274) ∨ z.pc = (S.prog.env t).code.length

private theorem valid (hc : (S.prog.env t).code[s.pc]? = some (g,i))
    (hi : quiet i) (lo : 26 ≤ s.pc) (lt : s.pc < 274)
    (hv : Valid (S.prog.env t) s r z) :
    Local t r ∧ reach t z ∧ ∀ n ≤ 16, z.regs n = s.regs n := by
  rw [Valid,hc] at hv
  obtain ⟨ha,keep,jump⟩ := silent hi
  rcases post_of_step hv with ⟨_,u,c,h⟩|⟨_,rfl,rfl⟩
  · refine ⟨local_step ha h,?_⟩
    rcases jump with ⟨k,rfl,lk,hk⟩|hw
    · cases h
      exact ⟨.inl ⟨lk,hk⟩,fun _ _ => rfl⟩
    rcases Sym.step_frame hw h with ⟨he,hk⟩|⟨_,he,hk⟩
    · exact ⟨.inl ⟨by omega,by omega⟩,fun n hn => hk _ (keep n hn)⟩
    · exact ⟨.inr he,fun n hn => hk _ (keep n hn)⟩
  · exact ⟨by simp [Local],.inl ⟨Nat.le_succ_of_le lo,lt⟩,fun _ _ => rfl⟩

theorem next (h : OfText (S.prog.env t) chunkText.line 293 0) (lo : 26 ≤ s.pc)
    (lt : s.pc < 274) (hv : Next (S.prog.env t) s r z) :
    Local t r ∧ reach t z ∧ ∀ n ≤ 16, z.regs n = s.regs n := by
  have cert := reduced (s.pc-26) (by omega)
  rw [Nat.add_sub_of_le lo] at cert
  have hc := h.code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
  obtain ⟨g,i,hi⟩ : ∃ g i, chunkText.line s.pc = (g,i) := ⟨_,_,rfl⟩
  rw [hi] at hc cert
  rcases hv with v|f
  · exact valid hc cert lo lt v
  cases f with
  | error p line _ =>
    cases hc.symm.trans line
    refine ⟨local_fail (by simp [Local]),?_,?_⟩
    · unfold reach TState.past
      dsimp only
      split
      · exact .inr rfl
      · exact .inl ⟨by omega,by omega⟩
    · intro n hn
      exact ite_eq_right ((silent cert).2.1 n hn)
  | @unset _ _ _ _ full _ line _ _ does left =>
    cases hc.symm.trans line
    obtain ⟨hlocal,hz,_⟩ := valid (s:={s with regs := full}) hc cert lo lt does
    exact ⟨local_fail hlocal,hz,fun n hn => left _ ((silent cert).2.1 n hn)⟩

end Lachesis.SpeculativeTree.Chunk.Raw
