import Proofs.Snapshot.Fp8Gemm.Reader.Coordinates
import Proofs.Snapshot.Fp8Gemm.Defined.Meetings
import Proofs.Snapshot.Shared.Project.Unmasked

/-! # Where a thread is once the roles have separated

Past the common opening a thread is on its short way to its role, where every instruction has a step, or within its
role's lines, or at the exit. -/
namespace Lachesis.Gemm.Defined
open Front Project Flow Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat}

theorem Ready.clean {L : Type} [DecidableEq L] {e : Env Nat L} {s : State} (r : Ready e s) : s.fault = false := by
  obtain ⟨_,_,valid⟩ := r
  exact (Warp.stepFacts valid).1

/-- What one line of a run does to the registers. -/
theorem effect {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State} {r : StepOut L} {g : Guard Nat} {i : Instr Nat} (valid : Valid e s r z)
    (clean : z.fault = false) (site : e.code[s.pc]? = some (g,i)) :
    (∀ d ∉ Instr.dsts i, z.regs d = s.regs d) ∧ (g.eval e s = some false → z.regs = s.regs) ∧
      (g.eval e s = some true → Took e s i r z) := by
  obtain ⟨start,_,_,line,facts⟩ := Warp.stepFacts valid
  cases line.symm.trans site
  exact ⟨facts.regs clean,fun off => by rw [((skip site off start).2 _ _ valid).2]; rfl,fun on => took site on start valid⟩

/-- The part of a visit that reads the reply: 23 lines in a row, each with a step. -/
theorem probing {d : Client} {n : Nat} (role : View.assigned t d) (hi : n ≤ (v.book t).last) (entry : v.entry t ≤ (runs t).length) :
    ∃ p, v.head t n ≤ p ∧ (v.run t).Passage (v.head t n) p (Reader.sites d).header (Reader.sites d).probe ∧
      (∀ k, p ≤ k → k < p+23 → k ≤ (runs t).length → ((v.run t).st k).pc = (Reader.sites d).probe+(k-p)) ∧
      p+23 < v.head t (n+1) ∧
      (∀ k, p ≤ k → k < p+23 → k ≤ (runs t).length → Ready ((ℓ.prog program).env t) ((v.run t).st k)) ∧
      (p ≤ (runs t).length → (v.book t).raw n = (((v.run t).st (p+9)).regs (Reader.sites d).raw).getD 0) ∧
      (v.book t).read n = p+8 := by
  obtain ⟨site,s,eq⟩ := v.turns t role entry
  have r := s.visits.run n hi
  obtain ⟨after,far⟩ := s.span hi
  refine ⟨site n,after,r.prior,r.whereAt,far,fun k lo hi live => r.events.ready lo ?_ live,fun le => ?_,by rw [eq]; rfl⟩
  · exact hi.trans_eq (congrArg (site n + ·) Reader.length.symm)
  rw [eq]
  exact ite_eq_left le

/-- The thread's role. -/
abbrev part (t : Thread ℓ) : Job := job (ℓ.clusters.rank t.1) (t.2.val/32)

theorem staged (live : k ≤ (runs t).length) (past : 372 ≤ ((v.run t).st k).pc) :
    Ready ((ℓ.prog program).env t) ((v.run t).st k) ∨
    Exited ((ℓ.prog program).env t) ((v.run t).st k) ∨ v.entry t ≤ k ∧ (((v.run t).st k).pc = 1853 ∨ (part t).beginAt ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ (part t).finish) := by
  obtain ⟨p,s⟩ := (v.log t).chose
  have ge : p ≤ k := by
    by_contra! lt
    exact (s.head.inside (Nat.zero_le _) lt live).2.not_ge past
  rcases lt_or_ge k (v.entry t) with early|entered
  · refine .inl (s.dispatch.ready ge ?_ live)
    have size : (laws ((ℓ.prog program).env t) (.done (part t).delay)).length = (part t).delay := by
      simp [laws,Project.Word.expand]
    exact early.trans_eq (s.index.trans (congrArg (p + ·) size.symm))
  obtain ⟨j,band,q,_,near,last,pc⟩ := s.body
  rcases le_or_gt k j with on|off
  · have := band.bounds entered on live
    exact .inr (.inr ⟨entered,.inr this⟩)
  have := last.limit
  rcases (show k = q ∨ q < (runs t).length ∧ k = (runs t).length by omega) with rfl|⟨lt,rfl⟩
  · exact .inr (.inr ⟨entered,.inl (pc live)⟩)
  exact .inr (.inl (last.last lt).2)

/-- The way to a role meets nobody. -/
theorem dispatched {p m : Nat} (f : Frontier (v.run t) p 372 m 2) (live : p < (runs t).length)
    (quiet : Trace.unmaskedFor program.body (part t).delay 372) : (v.run t).Score p (v.entry t) [] := by
  obtain ⟨q,g⟩ := (v.log t).chose
  obtain rfl := g.arrives f live
  rw [g.index]
  exact Trace.Score.unmasked quiet (fun l => (f.active l).1)

/-- The lines past the common opening where a warp meets. -/
def meetings : List Nat := [456,512,544,813,814,817,916,932,951,972,991,1006,1026,1080,1086,1350,1403,1491,1501,1513,1601,
  1612,1624,1712,1723,1735,1736,1829,1842]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem listed : program.body.zipIdx.all (fun (l,p) =>
    l.2.mask.isNone || decide (p < 372) || meetings.contains p) = true := by by_reduction

/-- A thread at a failed meeting past the opening is at one of these lines. -/
theorem failing (live : k ≤ (runs t).length) (past : 372 ≤ ((v.run t).st k).pc) (bad : ((v.run t).st k).fault = true) :
    ((v.run t).st k).pc ∈ meetings := by
  cases k with
  | zero => rw [v.start] at bad; cases bad
  | succ k =>
    obtain ⟨same,hit⟩ := Trace.fault_line (x := v.run t) live bad
    rw [← same] at hit
    obtain ⟨⟨g,o⟩,line,mask⟩ := (Option.any_eq_true _ _).mp hit
    have := List.all_eq_true.mp listed ((g,o),_) (List.mk_mem_zipIdx_iff_getElem?.2 line)
    simpa [Option.isNone_eq_false_iff.mpr mask,past.not_gt] using this

end Lachesis.Gemm.Defined
