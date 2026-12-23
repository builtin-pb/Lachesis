import Proofs.Snapshot.Shared.Project.Edge
import Proofs.Snapshot.Shared.Project.Tally

/-!
# Balancing two streams without aligning their instruction positions

The potential is the number of outstanding occurrences at a PC.
Check its change locally on every edge. The resulting equality is
exact on every prefix, including one ending inside a loop and one
with instructions issued beyond a failed step.
-/
namespace Lachesis.Project
open Flow Warp

structure Balance where
  give : Nat → Bool
  take : Nat → Bool
  pending : Nat → Nat

namespace Balance

def edge (b : Balance) (p q : Nat) : Bool :=
  b.pending p + (b.give p).toNat == (b.take p).toNat + b.pending q

def check (b : Balance) (code : List Line) : Bool :=
  b.pending 0 == 0 && code.zipIdx.all fun ((g,i),p) =>
    edges (b.edge p) code.length p g i

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {b : Balance} {s z : State} {r : StepOut L} (ok : b.check e.code)

include ok

theorem step (issued : Issued e s r z) : b.edge s.pc z.pc := by
  obtain ⟨g,i,line,_⟩ := issued.frame
  exact issued.edge line (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    ((g,i),s.pc) (List.mk_mem_zipIdx_iff_getElem?.mpr line))

theorem exact_at (x : Trace e rs) (start : (x.st 0).pc = 0) {k : Nat} (live : k ≤ rs.length) :
    tally (fun i => b.give (x.st i).pc) k =
      tally (fun i => b.take (x.st i).pc) k + b.pending (x.st k).pc := by
  induction k with
  | zero => rw [start,beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1]; rfl
  | succ k ih =>
    have eq := beq_iff_eq.mp (step ok (x.step (List.getElem?_eq_getElem (show k < rs.length from live))))
    rw [tally,tally,ih (by omega)]
    omega

end Balance
end Lachesis.Project
