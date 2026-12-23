import Proofs.Snapshot.Shared.Project.Derive

/-! # Observe a computed register long after a once-only block -/

namespace Lachesis.Project.Relay.Calculation
open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {a b c i j d n : Nat} {x : Trace e rs} {ins : List Nat}
  {program : Calculation} {vs : Values}

theorem retained (start : x.st 0 = e.start) (initial : e.entry = 0)
    (once : Interval.check ⟨0,b,[]⟩ e.code)
    (keep : Interval.check ⟨b+1,c,[d]⟩ e.code)
    (cert : program.valid e.code a (b+1) ins [d])
    (live : j ≤ rs.length) (lo : b < (x.st j).pc) (hi : (x.st j).pc ≤ c)
    (seed : ∀ z < j, (x.st z).pc = b → ∃ k ≤ z, (x.st k).pc = a ∧ Has (x.st k) vs)
    (result : program.apply vs = [(d,some n)])
    (input : values (valuation vs) (parameters ins) = vs := by exact inputs (by decide) rfl rfl) :
    (x.st j).regs d = some n := by
  have base : (x.st 0).pc = 0 := by rw [start]; exact initial
  obtain ⟨z,lt,atZ,after,frame⟩ := Interval.source x keep base live lo hi
  obtain ⟨k,before,pc,init⟩ := seed z lt atZ
  obtain ⟨u,block,out⟩ := move x start cert (i := k) (fun _ => ⟨pc,init⟩) result input
  have le : z+1 ≤ rs.length := lt.trans_le live
  have pos : u = z+1 := by
    rcases lt_trichotomy u (z+1) with early | eq | late
    · have high : b < (x.st u).pc := by rw [block.endAt (early.le.trans le)]; omega
      exact (x.past_head once high (Nat.le_of_lt_succ early) (lt.le.trans live)).ne atZ.symm
        |>.elim
    · exact eq
    exact ((block.inside (by omega) late le).2.not_ge after.1).elim
  subst u
  exact (frame _ List.mem_cons_self).trans (out le).2.1

theorem saved (start : x.st 0 = e.start) (initial : e.entry = 0)
    (ab : a < b) (entered : Interval.check ⟨a+1,b,[]⟩ e.code)
    (once : Interval.check ⟨0,b,[]⟩ e.code)
    (keep : Interval.check ⟨b+1,c,[d]⟩ e.code)
    (cert : program.valid e.code a (b+1) ins [d])
    (live : j ≤ rs.length) (lo : b < (x.st j).pc) (hi : (x.st j).pc ≤ c)
    (seed : ∀ k < j, (x.st k).pc = a → Has (x.st k) vs)
    (result : program.apply vs = [(d,some n)])
    (input : values (valuation vs) (parameters ins) = vs := by exact inputs (by decide) rfl rfl) :
    (x.st j).regs d = some n := by
  refine retained start initial once keep cert live lo hi ?_ result input
  intro z lt atZ
  have base : (x.st 0).pc = 0 := by rw [start]; exact initial
  obtain ⟨k,before,pc,_,_⟩ := Interval.source x entered base (lt.le.trans live)
    (ab.trans_eq atZ.symm) atZ.le
  exact ⟨k,before.le,pc,seed k (before.trans lt) pc⟩

end Lachesis.Project.Relay.Calculation
