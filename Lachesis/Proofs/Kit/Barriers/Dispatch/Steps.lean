import Proofs.Kit.Barriers.Dispatch.Frontier
import Proofs.Kit.Barriers.Program.ResumeProof

/-! # Following one issued record in the mailbox graph -/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Front Prog

/-- A counted event comes from an actual execution of the instruction. -/
inductive Label (m : Monitor) (e : Env Nat Loc) (s : State) (r : StepOut Loc) (s' : State)
    (q : Cursor) : Signal → Prop
  | skipped {g i} : e.code[s.pc]? = some (g,i) → g.eval e s = some false → r = ⟨[],[]⟩ → Label m e s r s' q .quiet
  | missed : NoStep e s → r = ⟨[],[]⟩ → Label m e s r s' q .quiet
  | taken {a g i} : e.code[s.pc]? = some (g,i) → g.eval e s = some true →
      m.signal q (g,i) (s.val e) = some a → Took e s i r s' → Label m e s r s' q a

variable {m : Monitor} {role : Nat} {d : KDecoded} {p : Program} {inp : Inputs}
  {states : Graph} {q : Cursor} {s s' : State} {v : Site} {g : Guard Nat} {i : Instr Nat}
  {h : Head} {a : Signal} {b : Bank} {ℓ : KLaunch} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {r : StepOut Loc} {u : Uses}


/-- A fault is only possible at an enabled meeting. -/
def AtFault (env : Env Nat Loc) (s : State) := s.fault = true →
  ∃ g i, env.code[s.pc]? = some (g,i) ∧ i.mask.isSome ∧ g.eval env s = some true

theorem valid_fault {env : Env Nat Loc} (hv : Valid env s r s') : AtFault env s' := by
  intro hf
  obtain ⟨g,i,x,z,line,mask,meet,_⟩ := Warp.step_fault hv hf
  obtain ⟨_,g',i',site,facts⟩ := Warp.stepFacts hv
  cases site.symm.trans line
  have on := (facts.meet _ _ _ meet).2.1
  rw [Warp.fault_state hv hf]
  refine ⟨g,i,line,mask,?_⟩
  cases g <;> exact on

theorem Reached.move (reach : Reached p states s q)
    (same : Watch.next p s'.pc = Watch.next p s.pc)
    (keep : ∀ k ∈ (p.sites[Watch.next p s.pc]?.getD {}).live, s'.regs k = s.regs k) :
    Reached p states s' q := by
  obtain ⟨b,x,hb,base,h⟩ := reach
  refine ⟨b,x,hb,?_,?_⟩
  · rw [same]
    exact fun k hk => (keep k hk).trans (base k hk)
  · simpa only [Watch.trim,same] using h

theorem Closed.off (check : Closed m d p inp role states) (reach : Reached p states s q)
    (site : p.sites[s.pc]? = some v) (off : v.active = false)
    (hv : Valid ((ℓ.prog d).env t) s r s') (good : s'.fault = false) :
    Reached p states s' q ∧ Label m ((ℓ.prog d).env t) s r s' q .quiet := by
  obtain ⟨_,keep,_,y,after,eq⟩ := inactive (e := (ℓ.prog d).env t) (inp := inp) check.ready.codeEq check.ready.ok hv good site off
  refine ⟨reach.move (by simp [Watch.next,after,site,eq]) (by simpa [Watch.next,site] using keep),?_⟩
  obtain ⟨_,g,i,line,_⟩ := Warp.stepFacts hv
  rw [Valid,line] at hv
  rcases post_of_step hv with ⟨on,step⟩ | ⟨no,empty,-⟩
  · have noSrc := (inactive_line check line site off).2
    have free : m.band.allow (g,i) [] := by unfold Band.allow; split <;> first | rfl | contradiction
    exact .taken line on (by simp [signal,noSrc,free]) step
  exact .skipped line no empty

private theorem succs {j k n} (support : uses i = some u) (ne : i ≠ .exit)
    (next : k = dest n j i ∨ branch b g ≠ some true ∧ k = j+1) :
    k ∈ Warp.succs j g i := by
  rcases next with rfl|⟨no,rfl⟩
  · cases i <;> first | contradiction | (simp [dest,Warp.succs]; split <;> simp) | simp [dest,Warp.succs]
  cases g
  · exact (no rfl).elim
  cases i <;> simp [Warp.succs]

private theorem past_off (check : Closed m d p inp role states) (reach : Reached p states s q)
    (shape : ℓ.cluster = (1,1,1)) (hw : inp.window = ((ℓ.prog d).env t).window)
    (line : ((ℓ.prog d).env t).code[s.pc]? = some (g,i)) (support : uses i = some u)
    (site : p.sites[s.pc]? = some v) (off : v.active = false)
    (no : NoStep ((ℓ.prog d).env t) s) (past : Past ((ℓ.prog d).env t) s s')
    (fault : s.fault = true → i.mask.isSome ∧ g.eval ((ℓ.prog d).env t) s = some true) :
    Reached p states s' q := by
  have mask : i.mask.isSome = false := by
    have h := (inactive_line check line site off).1
    simp only [boundary,Bool.or_eq_false_iff] at h
    exact h.1.1
  have empty : Holds (fun _ => 0) (∅ : Bank) s := by intro _ _ h; simp at h
  obtain ⟨_,next,_⟩ := resume_past shape hw empty line support no past fault
  have path := (or_assoc.mpr next).resolve_right (by simp [mask])
  change d.body[s.pc]? = _ at line
  have lt := (List.getElem?_eq_some_iff.mp line).1
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check.ready.ok).2 _
    (List.mem_range.mpr (show s.pc < p.code.size by simpa [check.ready.codeEq] using lt))
  cases ht : p.sites[v.next]? with
  | none => simp [Program.localCheck,check.ready.codeEq,line,site,off,support,ht] at pass
  | some y =>
    simp only [Program.localCheck,check.ready.codeEq,List.getElem?_toArray,line,site,off,
      Bool.false_eq_true,ite_false,support,ht,Bool.and_eq_true,Bool.not_eq_true',
      List.all_eq_true,Option.any_eq_true,beq_iff_eq] at pass
    obtain ⟨⟨⟨⟨_,notExit⟩,_⟩,pres⟩,follow⟩ := pass
    obtain ⟨z,new,eq⟩ := (follow _ (succs support (by rintro rfl; contradiction) path)).2
    refine reach.move (by simp [Watch.next,new,site,eq]) ?_
    intro k live
    simp only [Watch.next,site,ht,Option.map_some,Option.getD_some] at live
    exact past_regs line past _ fun mem => Bool.false_ne_true
      ((pres k mem).symm.trans (Std.HashSet.mem_iff_contains.mp live))

variable (check : Closed m d p inp role states)
  (shape : ℓ.cluster = (1,1,1)) (hw : inp.window = ((ℓ.prog d).env t).window)
  (must : ∀ {s : State} {q g i a}, m.signal q (g,i) (s.val ((ℓ.prog d).env t)) = some a → a ≠ .quiet →
    g = none ∧ i.mask = none ∧ Can ((ℓ.prog d).env t) s i)

include check shape hw must

theorem Closed.missed (reach : Reached p states s q)
    (line : ((ℓ.prog d).env t).code[s.pc]? = some (g,i)) (support : uses i = some u)
    (no : NoStep ((ℓ.prog d).env t) s) (past : Past ((ℓ.prog d).env t) s s') (wf : AtFault ((ℓ.prog d).env t) s) (late : q.late) :
    Reached p states s' q := by
  have fault : s.fault = true → i.mask.isSome ∧ g.eval ((ℓ.prog d).env t) s = some true := by
    intro hf
    obtain ⟨_,_,here,h⟩ := wf hf
    cases here.symm.trans line
    exact h
  obtain ⟨v,site⟩ := check.ready.site line
  cases active : v.active
  · exact past_off check reach shape hw line support site active no past fault
  obtain ⟨h,a,pc,hb,_,ins,more⟩ := check.here reach line site active
  obtain ⟨on,next,bank⟩ := resume_past shape hw hb line support no past fault
  have seen := signal_eq hw hb (inspect_on ins on).2.1
  have quiet : a = .quiet := by
    by_contra bad
    obtain ⟨rfl,plain,can⟩ := must seen bad
    have good := Bool.eq_false_of_not_eq_true fun h => by simpa [plain] using (fault h).1
    obtain ⟨_,_,hv⟩ := Can.valid line rfl good can
    exact no.2 _ _ hv
  subst a
  apply at_head bank
  apply more
  have code : p.code.size = ((ℓ.prog d).env t).code.length := by rw [check.ready.codeEq,List.size_toArray]; rfl
  simp only [options,pc,late,code,show (branch h.resume g == some false) = false by simp [on],
    Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.false_and,Cursor.after]
  rcases next with go | ⟨off,fall⟩ | ⟨mask,same⟩
  · by_cases yes : branch h.resume g = some true <;> simp [go,yes]
  · simp [fall,off]
  · simp [mask,same]

theorem Closed.valid_step (reach : Reached p states s q)
    (line : ((ℓ.prog d).env t).code[s.pc]? = some (g,i)) (support : uses i = some u)
    (hv : Valid ((ℓ.prog d).env t) s r s')
    (ordinaryStep : q.late = false → s'.fault = false → g.eval ((ℓ.prog d).env t) s = some true →
      Took ((ℓ.prog d).env t) s i r s' → ∀ b, Holds (fun _ => 0) b s → Holds (fun _ => 0) (m.ordinary inp b s.pc i) s') :
    ∃ a, m.permits role inp.elected q a ∧ Label m ((ℓ.prog d).env t) s r s' q a ∧ Reached p states s' (q.after a) := by
  obtain ⟨v,site⟩ := check.ready.site line
  obtain ⟨_,_,_,atPc,facts⟩ := Warp.stepFacts hv
  cases atPc.symm.trans line
  by_cases active : v.active
  swap
  · have good : s'.fault = false := Bool.eq_false_of_not_eq_true fun hf => by
      obtain ⟨_,_,_,_,eq,mask,_⟩ := Warp.step_fault hv hf
      cases eq.symm.trans line
      have absent := (inactive_line check line site (by simpa using active)).1
      simp [boundary,mask] at absent
    obtain ⟨next,desc⟩ := check.off reach site (by simpa using active) hv good
    exact ⟨.quiet,rfl,desc,next⟩
  obtain ⟨h,a,pc,hb,_,ins,more⟩ := check.here reach line site active
  have step := hv
  rw [Valid,line] at step
  rcases post_of_step step with ⟨on,take⟩ | ⟨no,empty,rfl⟩
  · have ne : branch h.resume g ≠ some false := fun bad => by cases (hb.branch ((ℓ.prog d).env t) bad).symm.trans on
    obtain ⟨_,read,perm⟩ := inspect_on ins ne
    have seen := signal_eq hw hb read
    refine ⟨a,perm,.taken line on seen take,?_⟩
    cases good : s'.fault with
    | true =>
      obtain ⟨_,_,_,_,eq,mask,_⟩ := Warp.step_fault hv good
      cases eq.symm.trans line
      have quiet : a = .quiet := by
        by_contra bad
        rw [(must seen bad).2.1] at mask
        contradiction
      rw [quiet,Warp.fault_state hv good]
      exact reach
    | false =>
      have after : Holds (fun _ => 0)
          (if q.late then resumeBank inp h.resume s.pc i else m.ordinary inp h.resume s.pc i) s' := by
        split
        · exact resume_took shape hw hb take good
        exact ordinaryStep (by simpa using ‹¬q.late = true›) good on take _ hb
      apply at_head after
      apply more
      have next : s'.pc = dest p.code.size s.pc i := by
        rw [check.ready.codeEq,List.size_toArray]
        exact dest_of_next support on (facts.pc good)
      simp [options,pc,ne,next]
  · have ne : branch h.resume g ≠ some true := fun bad => by cases (hb.branch ((ℓ.prog d).env t) bad).symm.trans no
    refine ⟨.quiet,rfl,.skipped line no empty,at_head hb.adv (more _ ?_)⟩
    simp only [options,pc,TState.adv,show (branch h.resume g == some true) = false by simp [ne],
      Bool.false_eq_true,ite_false,Cursor.after]
    split <;> simp

omit shape must in
theorem Closed.ordinary_step {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {j : Nat}
    {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool}
    (block : Warp.Blk ℓ) (met : (ℓ.prog d).Met runs)
    (elec : Warp.Elections ℓ d runs wins) (winner : inp.elected = wins t)
    (mapped : ∀ {a z}, ((ℓ.prog d).env t).mapa a 0 = some z → z = a)
    (hj : (runs t)[j]? = some r)
    (line : d.body[((tape t).st j).pc]? = some (g,i))
    (live : ((tape t).st (j+1)).fault = false) (on : g.eval ((ℓ.prog d).env t) ((tape t).st j) = some true)
    (ht : Took ((ℓ.prog d).env t) ((tape t).st j) i r ((tape t).st (j+1))) (b : Bank)
    (hb : Holds (fun _ => 0) b ((tape t).st j)) :
    Holds (fun _ => 0) (m.ordinary inp b ((tape t).st j).pc i) ((tape t).st (j+1)) := by
  obtain ⟨_,_,_,code,facts⟩ := Warp.stepFacts ((tape t).step hj)
  cases code.symm.trans line
  unfold ordinary
  split_ifs with kept
  · exact Queries.ignores hb (facts.regs live)
  refine revise_holds hw hb ht ?_ (facts.regs live)
  apply known_reply (tape := tape) elec winner mapped (List.getElem?_eq_some_iff.mp hj).1 live line on
  rintro dst aux a k rfl
  obtain ⟨C,ok⟩ := check.uniform
  obtain ⟨z,step⟩ := ht
  exact Warp.prologue.broadcast ok block met tape hj (by simpa using kept) line step live

end Lachesis.Flow.Barriers.Mailbox.Monitor
