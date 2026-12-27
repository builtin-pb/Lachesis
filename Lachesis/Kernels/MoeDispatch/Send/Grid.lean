import Kernels.MoeDispatch.Send.Plan
import Kernels.MoeDispatch.Observed
import Kernels.MoeDispatch.Launch.Grid
import Kernels.MoeDispatch.Combine.Hit

/-! # All global effects follow the grid wait -/

namespace Lachesis.Dispatch
open Front Exec
open Combine (Hit)
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k n : Nat} {e : H.E}

namespace Send

theorem arg_off {a b : Nat} (hk : t.1.val/8%6 = 1)
    (h : Hit H t i k e (scalar (S:=S) t.1 a b)) (lim : a < 8) : False := by
  apply h.param
  apply List.mem_of_getElem? (i:=a)
  rw [H.contract.call,hk]
  interval_cases a <;> rfl

theorem prior_off {rc : Record} (hk : t.1.val/8%6 = 1)
    (h : Hit H t i k e rc)
    (mem : (i,rc) ∈ admission t.1.val ++ beginGrid (S:=S) t.1 (entry t.1.val) n) : False := by
  rw [beginGrid,List.mem_append,List.mem_append] at mem
  rcases mem with a|a|a
  · unfold admission at a
    split at a
    · contradiction
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp a)).2
    exact h.empty rfl
  · simp only [arguments,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
    rcases a with m|m|m|m|m|m|m <;> obtain ⟨_,rfl⟩ := m <;> exact arg_off hk h (by decide)
  · obtain rfl := (Prod.mk.inj (List.mem_singleton.mp a)).2
    exact h.empty rfl

end Send

namespace History.Sends
open Send
variable (D : H.Sends)
include D

theorem past (hk : t.1.val/8%6 = 1) (h : H.Global t i k e) : H.PastGrid e := by
  obtain ⟨rc,hr,hit⟩ := Combine.issued h
  obtain ⟨x,ev⟩ := h.1
  have ha := D.aligned t hk
  have seen := ha.seen ev
  have eq := Option.some.inj (((D.path t).agree _ seen).symm.trans hr)
  let p := D.plan t hk
  let n := C.rows (t.1.val/48) (t.1.val%8)
  have lo : rowAt t.1.val n ≤ i := by
    by_contra! lt
    have hm := ((D.path t).record ha ev p.enter.path (Nat.zero_le _) lt).1
    rw [eq] at hm
    exact prior_off hk hit hm
  let g := if n = 0 then entry t.1.val+Site.emptyGrid else entry t.1.val+15
  have mem : (g,⟨[[.asyncWait .grid]],[]⟩) ∈
      admission t.1.val ++ beginGrid (S:=S) t.1 (entry t.1.val) n :=
    List.mem_append_right _ (List.mem_append_right _ (.head _))
  obtain ⟨_,hg,atG⟩ := p.enter.path.record mem
  have lt := hg.trans_le lo
  apply H.past_own (n:=0) (j:=0) ev lt
  rw [ownAt,(D.path t).agree _ (lt.trans seen),atG]
  rfl

end History.Sends
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Sends.past
