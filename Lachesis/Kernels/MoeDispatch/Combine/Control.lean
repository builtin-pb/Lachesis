import Kernels.MoeDispatch.Combine.Hit
import Kernels.MoeDispatch.Combine.Shared

/-! # The meeting words, shared sources and counts are private -/

namespace Lachesis.Dispatch.Combine.Hit
open Front Exec
open AllReduce (sharedBytes sharedVec)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k : Nat} {e : H.E} {r : Record} {x : Ev Location} {pc m arg : Nat} {u : Told}

private theorem internal (h : Hit H t i k e r)
    (closed : ∀ st ∈ r.own, ∀ x ∈ st, ∀ l ∈ x.fp, Static.internal t.1.val l) : False := by
  obtain ⟨st,x,hs,hx,_,b,hb,sp⟩ := h
  exact private_space (t:=t) (closed _ (List.mem_of_getElem? hs) _ hx _ hb) sp

theorem barrier (h : Hit H t i k e (Dispatch.barrier (S:=S) t m pc u)) : False := by
  apply h.internal
  simp [Dispatch.barrier,rendezvous,barEvs,History.meet,History.bar,Ev.fp,Static.internal]

theorem ballot (h : Hit H t i k e (Dispatch.ballot (S:=S) t m pc arg u)) : False := by
  apply h.internal
  simp [Dispatch.ballot,rendezvous,History.meet,Ev.fp,Static.internal]

theorem shared {name : String} {o n : Nat} {op}
    (h : Hit H t i k e ⟨[[.acc ⟨sharedBytes t.1.val t.2.1.val name o n,op⟩]],[]⟩) :
    False := by
  apply h.internal
  simp [Ev.fp,sharedBytes,Static.internal]

theorem shared_write {name : String} {o n v : Nat}
    (h : Hit H t i k e (writeVec (sharedVec t.1.val t.2.1.val name o n 1) .weak n [v])) :
    False := by
  apply h.internal
  simp [writeVec,sharedVec,sharedBytes,Ev.fp,Static.internal]

end Lachesis.Dispatch.Combine.Hit
