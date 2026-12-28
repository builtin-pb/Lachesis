import Kernels.FA4SplitContext.CombineControl
import Kernels.FA4SplitContext.TileSetup

/-! # Confining control transfers and destination registers in forward

Only the trap and descriptors need a separate argument. Both operations leave all
general registers alone. Failure, including an unset operand filled by
a pick, has the same conservative successor set as in combine. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Combine.Control
variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L} {g : Guard Reg}
  {op : Instr Reg} {u : Told} {v : Pick}

private def descriptor : Instr Reg → Bool
  | .tmapReplace .. | .tmapAcquire .. | .trap => true
  | _ => false

private theorem descriptorStep (hd : descriptor op)
    (h : Instr.step e s u v op = some (r,z)) : z = s.adv := by
  unfold descriptor at hd
  split at hd
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := h
    rfl
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,rfl⟩ := h
    rfl
  · cases h
  contradiction

private theorem descriptorValid (hd : descriptor op) (code : e.code[s.pc]? = some (g,op))
    (h : Valid e s r z) : z = s.adv := by
  unfold Valid at h
  rw [code] at h
  rcases post_of_step h with ⟨_,_,_,step⟩|⟨_,_,rfl⟩
  · exact descriptorStep hd step
  rfl

private theorem edge_aux (ok : (supported op || descriptor op) = true)
    (code : e.code[s.pc]? = some (g,op)) (h : Next e s r z) :
    z.pc ∈ targets s.pc e.code.length op ∧ ∀ d ∉ op.dsts, z.regs d = s.regs d := by
  rcases Bool.or_eq_true_iff.mp ok with ok|hd
  · exact Combine.Control.edge ok code h
  rcases h with h|h
  · rw [descriptorValid hd code h]
    exact ⟨by cases op <;> exact .head _,fun _ _ => rfl⟩
  cases h with
  | error pick line _ =>
    cases Option.some.inj (line.symm.trans code)
    constructor
    · simp only [TState.past]
      split <;> unfold targets <;> split <;> simp
    intro d hd
    simp only [TState.past,hd,↓reduceIte]
  | @unset _ _ _ _ full _ line _ _ v rest =>
    cases Option.some.inj (line.symm.trans code)
    have eq := descriptorValid (s:={s with regs:=full}) hd code v
    exact ⟨by rw [eq]; cases op <;> exact .head _,rest⟩

noncomputable def lineAt (pc : Nat) : Flow.Line :=
  if pc < 5309 then forward.line pc else if pc = 5309 then (none,.asyncWait .start) else (none,.bra 0)

set_option maxHeartbeats 4900000 in
set_option maxRecDepth 65536 in
private theorem allowed : (List.range 5311).all (fun i =>
    supported (lineAt i).2 || descriptor (lineAt i).2) = true := by decide +kernel

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}

theorem line_of {s : State} (H : History c S p f a) (ht : t.1.val = 1)
    (hc : (S.prog.env t).code[s.pc]? = some (g,op)) :
    s.pc < 5311 ∧ lineAt s.pc = (g,op) := by
  have code := (code H ht).1
  have length : forward.program.body.length = 5309 := by rw [forward.body]; simp
  have small := (List.getElem?_eq_some_iff.mp hc).1
  rw [code,List.length_append,length] at small
  have bound : s.pc < 5311 := small
  have text := (lateText H ht).code (Nat.blt_eq.mpr bound)
  refine ⟨bound,?_⟩
  unfold lineAt
  split
  · next h => exact Option.some.inj (((Tile.text H ht).code (Nat.blt_eq.mpr h)).symm.trans hc)
  next ge =>
    rw [code,List.getElem?_append_right (by omega),length] at hc
    split
    · next h => rw [h] at hc; exact Option.some.inj hc
    · next h => rw [show s.pc = 5310 by omega] at hc; exact Option.some.inj hc

theorem edge {s z : State} {r} (H : History c S p f a) (ht : t.1.val = 1)
    (hc : (S.prog.env t).code[s.pc]? = some (g,op)) (h : Next (S.prog.env t) s r z) :
    z.pc ∈ targets s.pc 5311 op ∧ ∀ d ∉ op.dsts, z.regs d = s.regs d := by
  obtain ⟨lim,eq⟩ := line_of H ht hc
  have ha := List.all_eq_true.mp allowed s.pc (List.mem_range.mpr lim)
  simp only [eq] at ha
  have len : (S.prog.env t).code.length = 5311 := by rw [(code H ht).1,forward.body]; simp
  rw [← len]
  exact edge_aux ha hc h

end Lachesis.FA4SplitContext.Tile
