import Proofs.Snapshot.Shared.Project.Guard

/-! # Recovering a register produced at a unique frontier -/
namespace Lachesis.Project.Frontier
open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs}
  {i j m n p q c b d a : Nat}

theorem retains (f : Frontier x i p m c) (next : Frontier x (i+1) (p+1) n b)
    (start : (x.st 0).pc = 0) (once : Interval.check ⟨0,p,[]⟩ e.code)
    (save : Interval.check ⟨p+1,q,[d]⟩ e.code)
    (live : j < rs.length) (lo : p < (x.st j).pc) (hi : (x.st j).pc ≤ q)
    (atNext : i+1 < rs.length → (x.st (i+1)).regs d = some a) :
    (x.st j).regs d = some a := by
  obtain ⟨k,lt,site,_,same⟩ := Interval.source x save start live.le lo hi
  have le : k ≤ i := by
    by_contra! later
    exact (Nat.not_lt.mpr (next.beyond once later (lt.trans live))) (by omega)
  have eq := le.eq_or_lt.resolve_right fun early =>
    (f.before early (lt.trans live).le).ne site
  subst k
  exact (same _ List.mem_cons_self).trans (atNext (Nat.lt_of_le_of_lt lt live))

end Lachesis.Project.Frontier
