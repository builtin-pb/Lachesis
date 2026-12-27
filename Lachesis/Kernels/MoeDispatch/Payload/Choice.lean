import Kernels.MoeDispatch.Maps.Route
import Kernels.MoeDispatch.Send.Scatter

/-! # From the published pointer to the booked ticket

Even a partial execution of a copy has passed the publication
barrier. The publisher has executed its map instructions and
the same ticket is available on both paths. -/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {t w : S.Thread} {ht : t.1.val/8%6=1} {d k : Nat} {e : H.E}
    (B : D.Counter) (ids : H.IDReads)
include B ids

theorem destination (live : Row (S:=S) C t) (hd : d < 4) (hu : w.2.2.val < 8)
    (read : D.Loaded t ht d k w.2.2.val e) (idx : w.1=t.1) (cta : w.2.1.val=t.2.1.val)
    (hw : w.1.val/8%6=1) :
    let p := D.plan t ht
    let q := D.plan w hw
    let j := t.1.val/48
    let r := t.1.val%8
    let z := t.2.1.val
    let a := w.2.2.val
    let peer := q.a.lane.peer a
    let go := ¬skip (p.ptr d k a)
    (go ↔ Dispatch.first C j r z a) ∧ (go → owner C j r z a = some peer ∧
      q.a.lane.ticket a%2^32 = H.slot j r peer z ∧ H.slot j r peer z < H.count j r peer) := by
  intro p q j r z a peer go
  have key : w.1.val/48=j := by rw [idx]
  have rank : w.1.val%8=r := by rw [idx]
  obtain ⟨f,pub,-⟩ := D.supplied live hd hu read idx cta rfl
  have hn : C.rows (w.1.val/48) (w.1.val%8) ≠ 0 := by rw [idx]; exact live
  obtain ⟨yes,no⟩ := B.values ids hw hn hu pub
    (le_trans (Nat.le_add_right _ 15) (q.map_cell d).le)
  have eq := D.choose live hd hu read idx cta rfl hw
  have yes' (fst : Dispatch.first C j r z a) :
      owner C j r z a = some peer ∧ q.a.lane.ticket a%2^32 = H.slot j r peer z ∧
        H.slot j r peer z < H.count j r peer ∧ go := by
    obtain ⟨s,own,who,ticket,lt⟩ := yes (by rw [key,rank,cta]; exact fst)
    simp only [key,rank,cta] at own ticket lt
    have bound := B.fits ids (by omega : t.1.val%8 < 8) (owner_lt own) (H.contract.bound t.1)
    have value : q.a.lane.ticket a = H.slot j r s z := ticket
    have stored : q.a.lane.ticket a % 2^32 = H.slot j r s z := by
      rw [value,Nat.mod_eq_of_lt (lt.trans bound.2)]
    have there : peer=s := who
    rw [there]
    refine ⟨own,stored,lt,eq.mpr ?_⟩
    change q.a.lane.ticket a%2^32 < C.slots (w.1.val/48)
    rw [stored,idx]
    exact lt.trans_le bound.1
  have back (sent : go) : Dispatch.first C j r z a := by
    by_contra notFirst
    have absent := (no (by rw [key,rank,cta]; exact notFirst)).2
    have hit := eq.mp sent
    rw [Plan.occupied,absent,show invalid%2^32 = 2^32-1 by decide] at hit
    have := (H.contract.valid.step _ (H.contract.bound w.1)).2.1.trans H.contract.valid.room
    omega
  refine ⟨⟨back,fun fst => (yes' fst).2.2.2⟩,fun sent => ?_⟩
  obtain ⟨own,ticket,lt,_⟩ := yes' (back sent)
  exact ⟨own,ticket,lt⟩

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.destination
