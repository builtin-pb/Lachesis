import Kernels.SpeculativeTree.ChunkRaw

/-! # The reduction leaves every component of the output address alone

An arbitrary response, even on a failed instruction, cannot target a
register feeding the guarded store. Only a branch can skip an instruction,
and only a failed barrier can take the thread out of the reduction. -/

namespace Lachesis.SpeculativeTree.Last.Raw
open Front Flow Chunk.Raw

variable {S : Launches} {t : S.Thread} {s z : State} {r : Record} {i : Instr Reg}

private def permitted (i : Instr Reg) : Bool :=
  allowed i || match i with
  | .atom _ (.sp .shared) .. => true
  | _ => false

open private shared from Kernels.SpeculativeTree.ChunkRaw in
private theorem locality (ha : permitted i) {u : Told} {c : Pick}
    (h : Instr.step (S.prog.env t) s u c i = some (r,z)) : Local t r := by
  unfold permitted at ha
  simp only [Bool.or_eq_true] at ha
  rcases ha with a|a
  · exact local_step a h
  split at a
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,_,hl,_,_,_,_,h⟩ := h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
    intro b hb _ l hm
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,Ev.acc.injEq] at hb
    subst b
    simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
    obtain ⟨_,_,hl⟩ := hl
    obtain ⟨_,_,hl⟩ := mapM_mem hl l hm
    exact shared hl
  · contradiction

def quiet (i : Instr Reg) : Bool :=
  permitted i && i.dsts.all (27 < ·) &&
    match i with
    | .bra k => decide (26 ≤ k ∧ k ≤ 669)
    | _ => decide (Sym.writes i = some i.dsts)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
private theorem reduced : ∀ k < 643, quiet (finalText.line (26+k)).2 := by decide +kernel

private theorem silent (h : quiet i) :
    permitted i ∧ (∀ n ≤ 27, n ∉ i.dsts) ∧
      ((∃ k, i = .bra k ∧ 26 ≤ k ∧ k ≤ 669) ∨ Sym.writes i = some i.dsts) := by
  simp only [quiet,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun n hn hm => Nat.not_le_of_lt (h.1.2 n hm) hn,?_⟩
  have hc := h.2
  split at hc
  next => exact .inl ⟨_,rfl,of_decide_eq_true hc⟩
  next => exact .inr (of_decide_eq_true hc)

def reach (t : S.Thread) (z : State) : Prop :=
  (26 ≤ z.pc ∧ z.pc ≤ 669) ∨ z.pc = (S.prog.env t).code.length

private theorem valid (hc : (S.prog.env t).code[s.pc]? = some (g,i))
    (hi : quiet i) (lo : 26 ≤ s.pc) (lt : s.pc < 669)
    (hv : Valid (S.prog.env t) s r z) :
    Local t r ∧ reach t z ∧ ∀ n ≤ 27, z.regs n = s.regs n := by
  rw [Valid,hc] at hv
  obtain ⟨ha,keep,jump⟩ := silent hi
  rcases post_of_step hv with ⟨_,u,c,h⟩|⟨_,rfl,rfl⟩
  · refine ⟨locality ha h,?_⟩
    rcases jump with ⟨k,rfl,lk,hk⟩|hw
    · cases h
      exact ⟨.inl ⟨lk,hk⟩,fun _ _ => rfl⟩
    rcases Sym.step_frame hw h with ⟨he,hk⟩|⟨_,he,hk⟩
    · exact ⟨.inl ⟨by omega,by omega⟩,fun n hn => hk _ (keep n hn)⟩
    · exact ⟨.inr he,fun n hn => hk _ (keep n hn)⟩
  · exact ⟨by simp [Local],.inl ⟨Nat.le_succ_of_le lo,lt⟩,fun _ _ => rfl⟩

theorem next (h : OfText (S.prog.env t) finalText.line 681 0) (lo : 26 ≤ s.pc)
    (lt : s.pc < 669) (hv : Next (S.prog.env t) s r z) :
    Local t r ∧ reach t z ∧ ∀ n ≤ 27, z.regs n = s.regs n := by
  have cert := reduced (s.pc-26) (by omega)
  rw [Nat.add_sub_of_le lo] at cert
  have hc := h.code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
  obtain ⟨g,i,hi⟩ : ∃ g i, finalText.line s.pc = (g,i) := ⟨_,_,rfl⟩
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

end Lachesis.SpeculativeTree.Last.Raw
