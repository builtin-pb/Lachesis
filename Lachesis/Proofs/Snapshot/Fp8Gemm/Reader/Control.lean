import Proofs.Snapshot.Fp8Gemm.Reader.Sites

/-! # One symbolic turn of the reply cursor in each client -/

namespace Lachesis.Gemm.Reader

open Project Flow Scheduler

noncomputable def checks (s : Sites) :=
  unmasked program.body s.first && unmasked program.body s.header &&
  unmasked program.body s.probe && straight program.body s.probe 23 &&
  unmasked program.body s.branch &&
  (setup s).any (fun xs => values (args 0 false) xs == cursor s 0) &&
  intact s.header s.probe [s.index,s.parity] program.body &&
  (finish s).any (correct s)

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

theorem checked (d : Client) : checks (sites d) := by cases d <;> by_reduction

theorem backedge (d : Client) :
    program.body[(sites d).branch]? = some (some ((sites d).more,true),.bra (sites d).header) := by
  cases d <;> by_reduction

end Lachesis.Gemm.Reader
