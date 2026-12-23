import Proofs.Snapshot.Shared.Slice.Table

/-! # Selecting the old value on a predicated assignment -/

namespace Lachesis.Slice
open Flow Project

def Table.select (b : Table) (pc d : Nat) (t : Term) : Guard Nat → Option Term
  | none => some t
  | some (r,positive) => do
    guard ((b.live pc).contains r ∧ (b.live pc).contains d)
    return if positive then .ternary .selp t (b.form d) (b.form r)
      else .ternary .selp (b.form d) t (b.form r)

variable {L : Type} {e : Env Nat L} {s : State} {b : Table}
  {g : Guard Nat} {d r : Nat} {t u : Term} {ρ : Valuation}

private theorem idempotent {n : Nat} (old : s.regs d = some n) :
    s.set d n = s := by
  have eq : (fun r => if r = d then some n else s.regs r) = s.regs := by
    funext r
    split <;> simp_all
  simp [TState.set,eq]

theorem Table.selected (h : Holds b s ρ)
    (ok : b.select s.pc d t g = some u) :
    ∃ on, g.eval e s = some on ∧
      s.set d (u.eval ρ) = if on then s.set d (t.eval ρ) else s := by
  rcases g with _|⟨r,pos⟩
  · exact ⟨true,rfl,by rw [(Option.some.inj (show some t = some u from ok))]; rfl⟩
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨⟩,go,rfl⟩ := ok
  obtain ⟨test,orig⟩ := (Option.guard_eq_some' _).mp go
  have val := h r (by simpa using test)
  have prev := idempotent (h d (by simpa using orig))
  refine ⟨(((b.form r).eval ρ != 0) == pos),by simp [Guard.eval,TState.val,val],?_⟩
  cases pos <;> by_cases eq : (b.form r).eval ρ = 0 <;>
    simp [Term.eval,AluOp.apply,eq,prev]

end Lachesis.Slice
