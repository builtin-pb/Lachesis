import Proofs.Snapshot.Shared.Project.Cursor
import Proofs.Snapshot.Fp8Gemm.CLC.Blocked

/-! # Restrict the progress argument to one active cluster -/
namespace Lachesis.Gemm

open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {i k m : Nat}
  {C : Stall (ℓ.prog program)}

structure Halt (v : View h C.runs C.H) (u : Fin ℓ.nctas) where
  aligned : v.name = C.label
  actual : ∀ t, (v.run t).st = (C.tape t).st
  stream : Flow.Barriers.Mailbox.Stream
  responses : CLC.Responses v u stream
  stop : Actor → Nat
  cursor : ∀ x, C.Cursor (place h u x) (stop x)
  stuck : ∃ x, C.Waiting (place h u x) (stop x)

namespace Halt

theorem locate (h : Host ℓ program a b c) (hang : (ℓ.prog program).Hangs) :
    ∃ (C : Stall (ℓ.prog program)) (v : View h C.runs C.H) (u : Fin ℓ.nctas),
      Nonempty (Halt v u) := by
  obtain ⟨C⟩ := Stall.of_hangs hang
  obtain ⟨part,units⟩ := C.index.restrict C.total C.events C.stuck C.restricted
  obtain ⟨v,aligned,actual⟩ := View.actual h part units C.admitted C.run C.tape
  obtain ⟨t,i,p⟩ := C.exists_wait
  generalize base : t.1 = u
  have here : InCluster ℓ u t := congrArg ℓ.clusters.clu (congrArg Fin.val base)
  obtain ⟨a,eq⟩ := place_covers h here
  rw [← eq] at p
  obtain ⟨stop,cursor,stuck⟩ := C.choose (place h u) (a := a) (fun x =>
    Eq.trans (local_to h u x) (Eq.symm (local_to h u a))) p
  obtain ⟨stream,R⟩ := CLC.responses v u C.run.2.2
  exact ⟨C,v,u,⟨⟨aligned,actual,stream,R,stop,cursor,stuck⟩⟩⟩

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "T" => place h u

theorem record (lt : i < f.stop x) : i < (C.runs (T x)).length :=
  lt.trans_le (f.cursor x).bound

theorem event {out : StepOut Loc} {ev : Ev Loc}
    (lt : i < f.stop x) (row : (C.runs (T x))[i]? = some out)
    (part : (out.own[k]?).bind (·[m]?) = some ev) :
    ∃ e, v.name e = .own (T x) i k m := by
  rw [f.aligned]
  apply (f.cursor x).earlier (v := ev) lt
  rw [ownAt,row]
  exact part

end Halt
end Lachesis.Gemm
