import Proofs.Snapshot.Shared.Project.Frontier
import Proofs.Snapshot.Shared.Project.Stretch

/-! # Record indices in a straight section -/
namespace Lachesis.Project.Frontier
open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs}
  {i j m n p c k : Nat} (f : Frontier x i p m c) (start : x.st 0 = e.start)
  (body : straight e.code p n)
include f start body

theorem mustPass (lt : k < n) (live : j < rs.length) (after : p+n ≤ (x.st j).pc) :
    i+k < j ∧ (x.st (i+k)).pc = p+k := by
  have l := f.passed live.le (by omega)
  have pc := (f.active (l.trans live)).1
  have pos : i+k < j := by
    by_contra! missed
    have eq := x.sequential start (i := i) (fun _ => pc) body (m := j-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le l.le] at eq
    omega
  exact ⟨pos,x.sequential start (fun _ => pc) body lt.le (by omega)⟩

theorem position (once : Interval.check ⟨0,p+n-1,[]⟩ e.code)
    (live : j < rs.length) (lo : p ≤ (x.st j).pc) (hi : (x.st j).pc < p+n) :
    j = i + ((x.st j).pc - p) := by
  have l : i ≤ j := by
    by_contra! earlier
    exact lo.not_gt (f.before earlier live.le)
  have pc := (f.active (l.trans_lt live)).1
  by_cases within : j < i+n
  · have eq := x.sequential start (i := i) (fun _ => pc) body (m := j-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le l] at eq
    omega
  have eq := x.sequential start (i := i) (fun _ => pc) body le_rfl (by omega)
  have := x.past_head (k := i+n) once (by omega) (by omega : i+n ≤ j) live.le
  omega
end Lachesis.Project.Frontier
