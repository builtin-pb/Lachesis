import Kernels.SparseAttention.AnswerMissing
import Kernels.FA4Causal.Ring.Last
import Kernels.SparseAttention.StartPath

/-! # All parity waits have the right answer at the first unserved checkpoint -/

namespace Lachesis.SparseAttention.Stall
open Front Exec CLC

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t : Thread k}
  {i n : Nat} {b : Bool} {x y : Val} {z : S.E}

theorem Pending.scheduler (w : S.Pending t i (offset b) n x y z)
    (done : Bank.Supplied S.H t (offset b) n) : False := by
  let C := S.H.started.clock
  obtain ⟨a,ha⟩ := w.test
  have h := C.due (S.H.past_of ha) w.site w.rec_
  obtain ⟨u,j,e,hc,hl,hr,he,_⟩ := C.path h.site.le ha (by simp [tcgen05,ha,tested]) b
  have fresh : C.Fresh u j e b := ⟨hl,hr,he⟩
  have hw := fresh.word (congrArg Fin.val hc)
  refine AnswersLast.not_blocked ?_ (S.blocked _ w.waits)
  refine Ring.Plan.Rules.parity_answer (D := S.D) (fun _ => trivial) (C.rules t.1)
    S.ok hw (by cases b <;> rfl) (fun l => ?_) ⟨_,_,_,_,_,_,w.ev⟩ ?_ (w.missing_scheduler h)
  · have fp := fresh.fp
    rw [hc] at fp
    change l ∈ S.G.fp z ↔ l ∈ S.H.X.fp e
    rw [fp]
    simp [Exec.fp,w.ev,waited,Ev.fp]
  · rintro j rfl
    exact C.filled done


theorem ready (S : Stall k d) : S.Ready := by
  intro t i p a b o phase wait tick done
  obtain ⟨x,y,w⟩ := wait.pending tick
  obtain ⟨_,_,tag,_⟩ := (Bank.clock S.H).tag tick
  have range := tag.word
  simp only [MbOp.offset,Bank.Word] at range
  by_cases low : o < 229624
  · exact Bank.pipeline w ⟨range.1,low⟩ done
  have eq : o = 229624 ∨ o = 229632 := by omega
  rcases eq with rfl|rfl
  · exact Pending.scheduler (b := false) w done
  · exact Pending.scheduler (b := true) w done

end Lachesis.SparseAttention.Stall
#print axioms Lachesis.SparseAttention.Stall.ready

