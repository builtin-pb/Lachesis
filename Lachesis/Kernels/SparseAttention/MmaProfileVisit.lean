import Kernels.SparseAttention.AtTick
import Kernels.SparseAttention.MmaProfileEvents
import Kernels.SparseAttention.MmaProfileProviders
import Kernels.SparseAttention.Execution

/-! # Selecting the elected issuer of a completed visit -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {c : Fin k.nctas} {r p I : Nat} {jobs : List Nat}

def Mma.thread (H : History k d) (c : Fin k.nctas) : Thread k :=
  (c,⟨256+k.leader c 8 full%32,by rw [H.setup.nthreads]; omega⟩)

theorem Mma.warp (H : History k d) (c : Fin k.nctas) : wp (thread H c) = 8 := by
  unfold wp thread; dsimp only; omega

theorem Mma.electedThread (H : History k d) (c : Fin k.nctas) : SparseAttention.elected (thread H c) := by
  unfold SparseAttention.elected
  rw [warp]
  unfold ln thread; dsimp only; omega

structure Mma.VisitWitness (H : History k d) (c : Fin k.nctas) (r p I : Nat) where
  issue : Mma.Profile (Mma.thread H c) (H.runs (Mma.thread H c)) r p I
  events : Mma.Events H.X issue
  providers : Mma.Providers k H.runs c r p I
  stamp : Tree.Stamped (H.AtTick (Mma.thread H c)) issue.items issue.pos
  sources : providers.Stamped H.AtTick

theorem Visit.witness (v : Visit k c 0 0 jobs r p I) (H : History k d)
    (exe : (k.prog d).Executes H.runs H.X)
    (paths : ∀ t : Thread k, t.1 = c → Tree.Traced (H.runs t) (H.AtTick t) 0 (Tree.program t jobs)) :
    Nonempty (Mma.VisitWitness H c r p I) := by
  obtain ⟨w,stamp⟩ := Visit.issuer (t := Mma.thread H c) v (paths _ rfl) (Mma.warp H c) (Mma.electedThread H c)
  obtain ⟨ev⟩ := w.events exe
  obtain ⟨sources,tags⟩ := v.providers H.setup paths
  exact ⟨w,ev,sources,stamp,tags⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.witness
