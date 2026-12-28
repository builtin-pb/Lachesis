import Kernels.MoeDispatch.Maps.Route
import Kernels.MoeDispatch.Launch.Writer
import Kernels.MoeDispatch.Launch.Ticket

/-! # Which copy instruction wrote a byte?

Recover, in order, payload, source and ticket, token, elected
destination lane, copying lane and iteration, and vector word.
The key is the physical offset for this call's actual stride. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}

structure Slice (D : H.Sends) (t : S.Thread) (ht : t.1.val/8%6=1)
    (j r q d k a b : Nat) (e : H.E) : Prop where
  idx : t.1.val=Dispatch.launch j 1 r
  row : t.2.1.val < C.rows j r
  small : d < 4
  lane : a < 8
  owns : Owns d t.2.2.val k
  elected : Dispatch.first C j r t.2.1.val a
  peer : owner C j r t.2.1.val a = some q
  booked : H.slot j r q t.2.1.val < H.count j r q
  writer : H.Writer t ((D.plan t ht).storeStep k a) q
    (Send.offset C j r d (H.slot j r q t.2.1.val)+byteAt t.2.2.val k) b e

def Packet (D : H.Sends) (j r q b : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ ht d k a, D.Slice t ht j r q d k a b e

namespace Slice
variable {t v : S.Thread} {ht : t.1.val/8%6=1} {hv : v.1.val/8%6=1}
    {j r s q d p k l a u b : Nat} {e f : H.E}
    (A : D.Slice t ht j r q d k a b e)
    (B : D.Slice v hv j s q p l u b f)

include A
theorem span : ∃ c < width d, b = Send.offset C j r d (H.slot j r q t.2.1.val)+c := by
  obtain ⟨lo,hi⟩ := A.writer.span
  have width := A.owns.offset.1
  exact ⟨b-Send.offset C j r d (H.slot j r q t.2.1.val),by omega,by omega⟩

theorem range :
    let start := At.array C.capacity (C.slots j) d + r*C.slots j*width d
    start ≤ b ∧ b < start+H.count j r q*width d := by
  obtain ⟨c,hc,h⟩ := A.span
  have bound := Nat.mul_le_mul_right (width d) A.booked
  rw [Nat.succ_mul] at bound
  rw [Send.offset,Nat.add_mul] at h
  dsimp only
  omega

private theorem separate (hr : r < 8) (below : H.slot j r q t.2.1.val < C.slots j) :
    At.array C.capacity (C.slots j) d ≤ b ∧ b < At.array C.capacity (C.slots j) (d+1) := by
  obtain ⟨c,hc,h⟩ := A.span
  have bound := Send.within (C:=C) hr A.small below
  exact ⟨by rw [h,Send.offset]; omega,by omega⟩

include B
theorem same (Z : D.Counter) (ids : H.IDReads) (hr : r < 8) (hs : s < 8) : e=f := by
  have hj : j < C.count := by
    have := H.contract.bound t.1
    have h := A.idx
    unfold Dispatch.launch at h
    omega
  have hq := owner_lt A.peer
  have ar := A.booked.trans_le (Z.fits ids hr hq hj).1
  have br := B.booked.trans_le (Z.fits ids hs hq hj).1
  obtain rfl : d=p := by
    have left := A.separate hr ar
    have right := B.separate hs br
    rcases lt_trichotomy d p with lt|eq|gt
    · have := At.array_le (c:=C.capacity) (m:=C.slots j) (p:=d+1) lt B.small.le; omega
    · exact eq
    have := At.array_le (c:=C.capacity) (m:=C.slots j) (p:=p+1) gt A.small.le; omega
  obtain ⟨x,hx,xa⟩ := A.span
  obtain ⟨y,hy,yb⟩ := B.span
  have pos : r*C.slots j+H.slot j r q t.2.1.val = s*C.slots j+H.slot j s q v.2.1.val := by
    have eq := Nat.add_left_cancel
      (show At.array C.capacity (C.slots j) d+((r*C.slots j+H.slot j r q t.2.1.val)*width d+x) =
        At.array C.capacity (C.slots j) d+((s*C.slots j+H.slot j s q v.2.1.val)*width d+y) by
        rw [← Nat.add_assoc,← Nat.add_assoc]; exact xa.symm.trans yb)
    have div := congrArg (· / width d) eq
    rwa [Nat.add_comm _ x,Nat.add_comm _ y,Nat.add_mul_div_right _ _ (by omega : 0 < width d),
      Nat.add_mul_div_right _ _ (by omega : 0 < width d),Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,
      Nat.zero_add,Nat.zero_add] at div
  obtain rfl : r=s := (ticket_row hr ar).2.1.symm.trans
    ((congrArg (· / C.slots j) pos).trans (ticket_row hs br).2.1)
  have va : visits C j r t.2.1.val q := ⟨a,A.lane,A.peer⟩
  have vb : visits C j r v.2.1.val q := ⟨u,B.lane,B.peer⟩
  have block := (Z.onto ids hr hq A.booked).unique ⟨A.row,va,rfl⟩
    ⟨B.row,vb,(Nat.add_left_cancel pos).symm⟩
  obtain rfl : a=u := (first_of_visits va).unique ⟨A.lane,A.elected,A.peer⟩
    ⟨B.lane,by rw [block]; exact B.elected,by rw [block]; exact B.peer⟩
  have aspan := A.writer.span
  have bspan := B.writer.span
  rw [block] at aspan
  let base := Send.offset C j r d (H.slot j r q v.2.1.val)
  have left := A.owns.inverse (b:=b-base) (by unfold base; omega) (by unfold base; omega)
  have right := B.owns.inverse (b:=b-base) (by unfold base; omega) (by unfold base; omega)
  obtain rfl : t=v := thread_ext (A.idx.trans B.idx.symm) block (left.1.trans right.1.symm)
  obtain rfl : k=l := left.2.trans right.2.symm
  exact A.writer.once B.writer

end Slice
end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.Slice.same
