import Kernels.SparseAttention.SafetyShared
import Kernels.SparseAttention.SafetyGlobal
import Kernels.SparseAttention.SafetyCell
import Kernels.SparseAttention.SafetyChecks
import Kernels.SparseAttention.HangResources

/-! # Cover every access and discharge the phase-window check -/
namespace Lachesis.SparseAttention.History
open Front Memory

variable {k : KLaunch} {d : KDecoded} {H : History k d} {e : H.E} {c p : Nat} {l : Loc}

theorem access (hr : (k.prog d).Runs H.runs) (he : (k.prog d).Executes H.runs H.X)
    (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (hit : H.X.In e l) :
    Secure H l ((k.prog d).Complete H.runs) ∧
    (H.X.mbUpdate e → 1 ≤ (H.X.rv e).phase → H.Queried e) := by
  by_cases grid : l.ByteAt none
  · exact ⟨global_safe he grid,fun up => (global_phase he grid ni hit up).elim⟩
  cases l with
  | heap => exact (grid rfl).elim
  | byte v p n =>
    cases p with
    | none => exact (grid rfl).elim
    | some p =>
      obtain ⟨c,u⟩ := p
      obtain ⟨rfl,rfl⟩ : v = smem ∧ u = none := (used ni hit).1
      exact shared he ni hm hit
  | cell c h z =>
    exact ⟨Safety.cell he (fun _ _ low => (H.order.shared he low (done := True)).feed)
      H.order c h z,fun up => (Safety.cell_phase H.order ni hit up).elim⟩
  | _ =>
    obtain ⟨secure,never⟩ := resources hr he (paths he) ni hit
      (by simp) (by simp) (by simp)
    exact ⟨secure,fun up => (never up).elim⟩

theorem cleared (hr : (k.prog d).Runs H.runs) (he : (k.prog d).Executes H.runs H.X) :
    ¬H.X.Race ∧ (∀ e, ¬H.X.ReadsLeftover e) ∧ ¬H.X.UnwaitedPhase ∧ ¬H.X.Invalid ∧
      ((k.prog d).Complete H.runs → ¬H.X.OutsideLifetime ∧ ¬H.X.Leak) := by
  obtain ⟨nums,race,old,valid,finish⟩ := checks he (fun ni hm hl => (access hr he ni hm hl).1)
  refine ⟨race,old,?_,valid,finish⟩
  rintro ⟨x,up,pos,no⟩
  obtain ⟨rd,_,obj⟩ := H.updating up
  by_cases nil : H.X.fp x = []
  · have data := (Safety.empty he nums rd.not_init (.inl rd) nil).1
    exact Bool.false_ne_true (data.1.symm.trans obj)
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nil
  exact no ((access hr he rd.not_init (.inl rd) (l := l) hl).2 up pos)

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.cleared
