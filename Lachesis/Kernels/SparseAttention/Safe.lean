import Kernels.SparseAttention.SafetyPass
import Kernels.SparseAttention.SafetyAccess
import Kernels.SparseAttention.Answer
import Kernels.SparseAttention.Hang
import Proofs.Kit.Ordinary

/-! # Safety of sparse prefill at every admitted size -/

namespace Lachesis.SparseAttention
open Front

theorem safe {k : KLaunch} {d : KDecoded} (h : Setup k d) : (k.prog d).Safe := by
  refine Prog.safe_of ?_ ⟨37975 * rows k + 230, ?_⟩ (no_hang h Stall.ready)
  · rintro ⟨runs,hi,E,X,he,ok,fail⟩
    exact (History.pass (H := .of h hi he ok) he).1 fail
  intro runs hr E X he ok nf
  let H := History.of h hr.issued he ok
  obtain ⟨race,old,phases,valid,finish⟩ := History.cleared (H := H) hr he
  have retry := (History.pass (H := H) he).2
  have fine : ¬X.Wrong := by
    rintro (r|⟨i,l⟩|p|v|c|f)
    exacts [race r,old i l,phases p,valid v,retry c,nf f]
  exact ⟨fun t => (History.bounded (H := H) he t).1, fine,
    fun done bad => bad.elim fine (fun b => b.elim (finish done).1 (finish done).2)⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.safe
