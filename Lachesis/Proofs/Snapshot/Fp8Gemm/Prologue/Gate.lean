import Proofs.Snapshot.Fp8Gemm.Prologue.Branch

/-! # The elected lane of the designated warp initializes a contiguous interval -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {l : Fin 32}
  {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

/-- Two predicates are formed in different registers depending on
allocation. Both registers were zeroed before the election. -/
structure Gate (p q target d flag tmp : Nat) (k : Nat := 0) : Prop where
  send : Send p d
  valid : target < 8
  test : Test (p+1) q d (d+2) .ne target
  lead : gap (p+3) (p+3+k) program.body
  code : Nominate (p+3+k) (d+3+k)
  zeroed : flag = d+3+k+1 ∨ flag = d+3+k+2
  ne : tmp ≠ flag
  set : program.body[p+3+k+4]? = some (some (d+3+k+4,true),.alu .mov flag [.imm 1])
  move : program.body[p+3+k+5]? = some (none,.alu .mov tmp [.reg (d+3+k+3)])
  vote : Test (p+3+k+6) q flag (d+3+k+5) .eq 0
  localSteps : gap (p+3+k+8) q program.body

namespace Gate
variable {target d flag tmp k : Nat} (g : Gate p q target d flag tmp k)
include g

theorem select (f : Together v.run r₀ w p m 0) (ht : t.1.val = r₀) (hw : t.2.val/32 = w)
    (b : Frontier (v.run t) i p m 0) :
    Frontier (v.run t) (i+3) (if w = target then p+3 else q) (m+1) 0 ∧
    (∀ j, j < (runs t).length → p+3 ≤ ((v.run t).st j).pc → ((v.run t).st j).pc < q →
      w = target) := by
  obtain ⟨next,reg⟩ := g.send.fetch f ht hw b
  apply g.test.branch (go := w = target) next reg
  have small := Nat.lt_of_lt_of_eq t.2.isLt (threads h)
  have lim := g.valid
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt (show w < 2^32 by omega),Nat.mod_eq_of_lt (show target < 2^32 by omega)]
  simp

theorem pick (f : Together v.run r₀ w (p+3+k) m 0)
    (elections : Warp.Elections ℓ program runs (won win))
    (ht : t.1.val = r₀) (hw : t.2.val/32 = w)
    (b : Frontier (v.run t) i (p+3+k) m 0) :
    ∃ j, Frontier (v.run t) j (if won win t then p+3+k+8 else q) (m+1) 0 ∧
      (∀ j, j < (runs t).length → p+3+k+8 ≤ ((v.run t).st j).pc → ((v.run t).st j).pc < q →
        won win t) := by
  obtain ⟨atSet,flags⟩ := g.code.offers f elections ht hw b
  have test (lt : i+4 < (runs t).length) :
      Guard.eval ((ℓ.prog program).env t) ((v.run t).st (i+4)) (some (d+3+k+4,true)) =
        some (won win t) := by
    have lead : ((v.run t).st (i+4)).regs (d+3+k+4) =
        some (if won win t then 1 else 0) := (flags lt).1
    cases h : won win t <;> simp [Guard.eval,TState.val,lead,h]
  obtain ⟨atCopy,changes⟩ := atSet.alu (vs := [1]) g.set test (fun _ => rfl)
  have flagSet (lt : i+5 < (runs t).length) :
      ((v.run t).st (i+5)).regs flag = some (if won win t then 1 else 0) := by
    have live : i+4 < (runs t).length := by omega
    have z : ((v.run t).st (i+4)).regs flag = some 0 := by
      rcases g.zeroed with eq | eq
      · rw [eq]; exact (flags live).2.1
      rw [eq]; exact (flags live).2.2.1
    rw [changes live]
    cases won win t <;> simp [z,AluOp.apply]
  obtain ⟨z,value⟩ : ∃ z, i+5 < (runs t).length → ((v.run t).st (i+5)).regs (d+3+k+3) = some z := by
    by_cases lt : i+5 < (runs t).length
    · obtain ⟨z,reg⟩ := (flags (by omega)).2.2.2
      refine ⟨z,fun _ => ?_⟩
      rw [atSet.frame (d := d+3+k+3) g.set (by
        have := g.zeroed; simp [Instr.dsts]; omega) (by omega)]
      exact reg
    exact ⟨0,fun l => (lt l).elim⟩
  obtain ⟨atVote,_⟩ := atCopy.alu (vs := [z]) (on := true) g.move (fun _ => rfl)
    (fun lt => by simp [TState.val,value lt])
  refine ⟨i+8,?_⟩
  apply g.vote.branch (val := if won win t then 1 else 0) (go := won win t) atVote
  · intro lt
    rw [atCopy.frame (d := flag) g.move (by simp [Instr.dsts,g.ne.symm]) (by omega)]
    exact flagSet (by omega)
  cases won win t <;> decide

theorem reach (f : Together v.run r₀ w p m 0)
    (elections : Warp.Elections ℓ program runs (won win)) :
    (∃ n, Together v.run r₀ w q n 0) ∧
      ∀ t : Thread ℓ, t.1.val = r₀ → t.2.val/32 = w →
        Through (v.run t) (p+3+k+8) q (w = target ∧ won win t) := by
  by_cases hit : w = target
  · have mid : Together v.run r₀ w (p+3+k) (m+1) 0 := by
      refine Together.skip (p := p+3) (fun t ht hw => ?_) g.lead
      obtain ⟨i,b⟩ := f t ht hw
      exact ⟨i+3,by simpa only [hit,ite_true] using (g.select f ht hw b).1⟩
    constructor
    · refine ⟨m+2,fun t ht hw => ?_⟩
      obtain ⟨_,b⟩ := mid t ht hw
      obtain ⟨i,a,_⟩ := g.pick mid elections ht hw b
      split at a
      · obtain ⟨k,_,atQ⟩ := a.gapTo g.localSteps
        exact ⟨k,atQ⟩
      exact ⟨i,a⟩
    intro t ht hw
    obtain ⟨_,b⟩ := mid t ht hw
    obtain ⟨i,a,only⟩ := g.pick mid elections ht hw b
    exact ⟨fun yes => ⟨_,i,by rw [ite_eq_left yes.2] at a; exact a⟩,
      fun j lt lo hi => ⟨hit,only j lt lo hi⟩⟩
  constructor
  · refine ⟨m+1,fun t ht hw => ?_⟩
    obtain ⟨i,b⟩ := f t ht hw
    exact ⟨i+3,by simpa only [hit,ite_false] using (g.select f ht hw b).1⟩
  intro t ht hw
  obtain ⟨_,b⟩ := f t ht hw
  exact ⟨fun h => (hit h.1).elim,fun j lt lo hi =>
    (hit ((g.select f ht hw b).2 j lt (by omega) hi)).elim⟩

end Gate

end Lachesis.Gemm.Prologue
