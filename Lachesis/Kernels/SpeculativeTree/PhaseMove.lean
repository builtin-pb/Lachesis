import Kernels.SpeculativeTree.PhaseCode

/-! # The label after a possibly failing step -/

namespace Lachesis.SpeculativeTree.Phase
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread} {s z : State} {r : Record}
  {g : Guard Reg} {i : Instr Reg} {pc m : Nat} {v : Told}

private theorem conflict : ¬Dispatch.Bar.Away (Dispatch.Bar.arrival (S.prog.env t) pc m v) := by
  intro ha
  let x : Ev Location := .acc ⟨[(S.prog.env t).bar 0], .rmw (.strong (.relaxed,.release) .cta)
    (.bar (0,none) 0 (S.prog.env t).ctaSize (weight (S.prog.env t))) none (v.own 2)⟩
  exact ha.2 [x] (by simp [Dispatch.Bar.arrival,barEvs,x]) x (by simp)
    t.1.val t.2.1.val (by simp [x,Ev.fp,History.bar])

include H in
open private warp from Kernels.MoeDispatch.Bar.Shape in
theorem arrived (line : (S.prog.env t).code[s.pc]? = some (g,i))
    (h : Next (S.prog.env t) s (Dispatch.Bar.arrival (S.prog.env t) pc m v) z) :
    barrier i ∧ s.pc = pc := by
  rcases h with val|f
  · rw [Valid,line] at val
    rcases post_of_step val with ⟨_,y,p,h⟩|⟨_,bad,_⟩
    · rcases Meet.line H line with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · have eq := (Prod.mk.inj (Option.some.inj h)).1
          have eq := congrArg (fun r => (r.own[0]?).bind (·[0]?)) eq
          simp only [Dispatch.Bar.arrival,syncEvs,meetEv,List.cons_append,List.getElem?_cons_zero,Option.bind_some,Option.some.injEq,Ev.meet.injEq] at eq
          exact ⟨rfl,congrArg Offer.site eq.2.1⟩
        · have eq := (Prod.mk.inj (Option.some.inj h)).1
          have eq := congrArg (fun r => r.own.length) eq
          exact (show (2:Nat) ≠ 4 by decide) eq |>.elim
      · exact (conflict (Dispatch.Bar.away other h)).elim
      · cases i <;> cases other
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,h⟩ := h
        exact (conflict (warp h)).elim
    · cases bad
  generalize hr : Dispatch.Bar.arrival (S.prog.env t) pc m v = r at f
  cases f with
  | error => cases hr
  | unset =>
    have hh := congrArg (fun r => r.own.getLast?) hr
    simp [Dispatch.Bar.arrival,barEvs,syncEvs,StepOut.fail] at hh

include H in
theorem after_bar (line : (S.prog.env t).code[s.pc]? = some (g,i))
    (hi : barrier i) (h : Next (S.prog.env t) s r z)
    (go : z.pc ≠ (S.prog.env t).code.length) :
    ∃ p m v, r = Dispatch.Bar.arrival (S.prog.env t) p m v := by
  obtain rfl := of_decide_eq_true hi
  have hg : g = none := by
    rcases Meet.line H line with eq|other|other
    · exact (Prod.mk.inj eq).1
    all_goals contradiction
  subst g
  have h : Valid (S.prog.env t) s r z := by
    rcases h with v|f
    · exact v
    have can := Dispatch.Bar.step (S.prog.env t) s Told.all Pick.all
    exact (f.noStep.2 _ _ (valid_of line can)).elim
  obtain ⟨v,p,h⟩ := valid_line line h
  rw [Dispatch.Bar.step (S.prog.env t)] at h
  split at h
  · cases h; exact ⟨_,_,_,rfl⟩
  · cases h; exact (go rfl).elim

private theorem valid_pc (hc : (S.prog.env t).code[s.pc]? = some (g,i))
    (hw : (∃ k, i = .bra k) ∨ Sym.writes i = some i.dsts)
    (h : Valid (S.prog.env t) s r z) (go : z.pc ≠ (S.prog.env t).code.length) :
    z.pc ∈ nextPC s.pc i ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
  rw [Valid,hc] at h
  rcases post_of_step h with ⟨_,_,_,h⟩|⟨_,rfl,rfl⟩
  · rcases hw with ⟨k,rfl⟩|hw
    · cases h
      exact ⟨by simp [nextPC],fun _ _ => rfl⟩
    rcases Sym.step_frame hw h with ⟨hz,hk⟩|⟨_,hz,_⟩
    · exact ⟨by rw [hz]; unfold nextPC; split <;> simp,hk⟩
    · exact (go hz).elim
  · exact ⟨by unfold nextPC; split <;> simp [TState.adv],fun _ _ => rfl⟩

theorem forward (hc : (S.prog.env t).code[s.pc]? = some (g,i))
    (hw : (∃ k, i = .bra k) ∨ Sym.writes i = some i.dsts)
    (h : Next (S.prog.env t) s r z) (go : z.pc ≠ (S.prog.env t).code.length) :
    z.pc ∈ nextPC s.pc i ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
  rcases h with v|f
  · exact valid_pc hc hw v go
  cases f with
  | error p line _ =>
    cases hc.symm.trans line
    refine ⟨?_,fun d hd => ite_eq_right hd⟩
    simp only [TState.past] at go ⊢
    split at go
    · contradiction
    · rw [ite_eq_right (by assumption)]
      unfold nextPC; split <;> simp
  | @unset _ _ _ _ full _ line _ _ does left =>
    cases hc.symm.trans line
    exact ⟨(valid_pc (s:={s with regs := full}) hc hw does go).1,left⟩

end Lachesis.SpeculativeTree.Phase
