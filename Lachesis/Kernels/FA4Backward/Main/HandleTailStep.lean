import Kernels.FA4Backward.Main.HandleTailResume

/-! # The actual instruction stream before deallocation

The canonical trace supplies the next step even on a thread that
issued past a fault. Until the free, every step is defined on the
same inputs. On proper continuation it preserves the warp number
and the written handle, and can reach the free only by loading 512.
-/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {s z : State}
    {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
    {acts : List Act} {e : Env Reg Place} {g : Guard Reg} {op : Instr Reg}

structure Range (s : State) : Prop where
  lo : 764 ≤ s.pc
  hi : s.pc ≤ 1609
  role : s.regs 38 = some 12
  set : s.regs 654 ≠ none
  count : s.pc = 1609 → s.regs 1193 = some 512

theorem Range.valid (b : Range s) (h : Active D t)
    (before : s.pc ≠ 1609) (walk : Going f finish t (correct s) acts)
    (next : Next (S.prog.env t) s r z) :
    Valid (S.prog.env t) s r z ∧ Valid (S.prog.env t) (correct s) r (correct z) := by
  have lim := b.hi
  have code := h.text.code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
  have clean := checked b.lo (by omega)
  generalize backward.line s.pc = entry at code clean
  have pc : (correct s).pc = s.pc := rfl
  have can := walk.active (by rw [pc,code]; rfl)
  have real : Valid (S.prog.env t) s r z := by
    rcases next with ok|bad
    · exact ok
    obtain ⟨q,y,v⟩ := can
    unfold Valid at v
    rw [pc,code] at v
    obtain ⟨u,w,did⟩ := v
    rw [guarded clean] at did
    obtain ⟨⟨q',z'⟩,yes,_⟩ := Option.map_eq_some_iff.mp did
    apply False.elim
    apply bad.noStep.2 q' z'
    unfold Valid
    rw [code]
    exact ⟨u,w,yes⟩
  refine ⟨real,?_⟩
  unfold Valid at real ⊢
  rw [pc,code]
  rw [code] at real
  obtain ⟨u,v,did⟩ := real
  exact ⟨u,v,by rw [guarded clean,did]; rfl⟩

private theorem successor (valid : StepFacts e s g op r z) (pass : r.fails = false)
    (check : fits op) :
    (764 ≤ z.pc ∧ z.pc < 1609) ∨ z.pc = s.pc + 1 := by
  have next := valid.pc pass
  unfold nextPc at next
  split at next
  · rw [← Option.some.inj next]
    exact .inl (by simpa [fits] using check)
  · cases check
  · cases check
  · cases next
  · exact .inr (Option.some.inj next).symm
  · cases next

private theorem columns (h : Active D t) (atCount : s.pc = 1608)
    (step : Valid (S.prog.env t) s r z) : z.regs 1193 = some 512 := by
  have state : At (fun _ => True) s 1608 s.meets [] :=
    ⟨atCount,rfl,by simp [Knows],trivial⟩
  have code : (S.prog.env t).code[s.pc]? =
      some (none,.alu .mov 1193 [.imm 512]) := by
    rw [atCount,h.text.code rfl]
    rfl
  obtain ⟨_,n,yes,after⟩ := alu_did h.text state (o:=.mov) (x:=1193)
    (as:=[.imm 512]) (ns:=[512]) rfl rfl (took code rfl step)
  have eq : n = 512 := (gives_apply rfl).mp yes
  subst n
  exact after.kn rfl

theorem Range.next (b : Range s) (h : Active D t) (before : s.pc ≠ 1609)
    (step : Valid (S.prog.env t) s r z) (pass : r.fails = false) : Range z := by
  have hi := b.hi
  have lo := b.lo
  have test := checked lo (by omega)
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨ok,warp⟩,set⟩,_⟩ := test
  have facts := factsAt h (p:=s.pc) rfl (Nat.blt_eq.mpr (by omega))
    (g:=(backward.line s.pc).1) (op:=(backward.line s.pc).2) rfl step
  have dest := successor facts pass ok
  refine ⟨by omega,by omega,(facts.regs 38 warp).trans b.role,?_,?_⟩
  · rw [facts.regs 654 set]
    exact b.set
  intro atEnd
  exact columns h (by omega) step

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.Range.next
