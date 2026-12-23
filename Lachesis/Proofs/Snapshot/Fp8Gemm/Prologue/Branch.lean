import Proofs.Snapshot.Fp8Gemm.Prologue.Warp

/-! # Passing or bypassing an initializer -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n i j : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

structure Test (p q src d : Nat) (what : Cmp) (target : Nat) : Prop where
  compare : program.body[p]? = some (none,.alu (.setp what 32 false) d [.reg src,.imm target])
  jump : program.body[p+1]? = some (some (d,true),.bra q)
  gt : p+2 < q
  once : Interval.check ⟨0,q-1,[]⟩ program.body

theorem Test.branch {src d n val : Nat} {what : Cmp} {go : Prop} [Decidable go]
    (test : Test p q src d what n) (f : Frontier (v.run t) i p m 0)
    (read : i < (runs t).length → ((v.run t).st i).regs src = some val)
    (cond : what.on 32 false val n = false ↔ go) :
    Frontier (v.run t) (i+2) (if go then p+2 else q) m 0 ∧
      (∀ j, j < (runs t).length → p+2 ≤ ((v.run t).st j).pc → ((v.run t).st j).pc < q → go) := by
  obtain ⟨a,reg⟩ := f.alu (vs := [val,n]) (on := true) test.compare (fun _ => rfl)
    (fun lt => by simp [TState.val,read lt])
  have value (lt : i+1 < (runs t).length) :
      ((v.run t).st (i+1)).regs d = some ((AluOp.setp what 32 false).apply [val,n]) := by
    rw [reg (by omega)]
    simp
  have gate := a.jump (v.start t) test.jump value (by have := test.gt; omega)
  have iff : (AluOp.setp what 32 false).apply [val,n] = 0 ↔ go := by
    simp [AluOp.apply,← cond]
  simp only [iff] at gate
  refine ⟨gate,?_⟩
  intro j live lo hi
  by_contra miss
  rw [ite_eq_right miss] at gate
  by_cases earlier : j < i+1
  · have := a.before earlier live.le
    omega
  by_cases here : j = i+1
  · subst j
    have := (a.active live).1
    omega
  exact hi.not_ge (gate.beyond test.once (by omega) live)

structure Through (s : Trace ((ℓ.prog program).env t) (runs t)) (p q : Nat) (go : Prop) : Prop where
  atStart : go → ∃ m i, Frontier s i p m 0
  only : ∀ i, i < (runs t).length → p ≤ (s.st i).pc → (s.st i).pc < q → go

end Lachesis.Gemm.Prologue
