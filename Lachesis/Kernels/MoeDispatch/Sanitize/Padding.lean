import Kernels.MoeDispatch.Sanitize.Order
import Kernels.MoeDispatch.Sanitize.Trace
import Kernels.MoeDispatch.Launch.Delivered
import Kernels.MoeDispatch.Launch.Latest

/-! # Unused tickets retain the sanitizer's all-ones ID words -/

namespace Lachesis.Dispatch.RowWrites
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {j r q s k : Nat} {n : Nat → Nat} (W : RowWrites F) (U : Fences F)

include W U in
private theorem stored {t : S.Thread} {i z : Nat} {e : H.E}
    (hq : q < 8) (idx : t.1.val = launch j 2 q)
    (low : At.payload C.capacity ≤ z) (high : z+4 ≤ At.array C.capacity C.capacity 4)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val q z 4,.write .weak (2^32-1)⟩)) :
    word H.X (launch j 2 q) q z (2^32-1) := by
  have ni := not_init_own ev
  have at_ := (H.own_launch ev).trans idx
  refine ⟨?_,fun b hb => ⟨e,ni,at_,History.put_word hq hb ev⟩⟩
  intro b hb
  have put := History.put_word hq hb ev
  refine ⟨e,put,.inr (by unfold launch at at_ ⊢; omega),H.latest_store put ?_⟩
  intro f wr nf hit le
  have mem : H.X.In e (byte q (z+b)) := by
    obtain ⟨_,_,p,_⟩ := put
    exact List.mem_of_getElem? p
  have bound : H.X.launchAt f/8 ≤ H.X.launchAt e/8 := by
    obtain ⟨u,_,_,_,_,hf,h⟩ := W.input hq (low.trans (Nat.le_add_right z b))
      (by omega) wr nf hit
    rw [H.own_launch hf] at le ⊢
    unfold launch at le at_
    rcases h with ⟨hk,_⟩|⟨hk,_⟩ <;> omega
  exact (W.input_le U hq (low.trans (Nat.le_add_right z b)) (by omega) wr nf hit put.1 ni mem bound
    (by unfold launch at at_; omega)).imp_right And.right

include W U in
theorem padding (K : Exchange.Clock H)
    (plans : ∀ t : S.Thread, t.1.val/8%6 = 2 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (exits : ∀ t : S.Thread, t.1.val = launch j 2 q → ∃ a k e, H.X.ev e = .own t a k .exit)
    (counts : CountReads H j q n) (hj : j < C.count) (hq : q < 8) (hr : r < 8)
    (pad : n r ≤ s) (hs : s < C.slots j) (hk : k < 8) :
    word H.X (launch j 2 q) q (At.array C.capacity (C.slots j) 2+
      32*(r*C.slots j+s)+4*k) (2^32-1) := by
  have live := (ticket_row hr hs).1
  obtain ⟨t,idx,where_⟩ := H.contract.sanitize_lane hj hq live
  have ended := exits t idx
  have tk : t.1.val/8%6 = 2 := by unfold launch at idx; omega
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = q := by unfold launch at idx; omega
  obtain ⟨P,pa⟩ := plans t tk
  obtain ⟨p⟩ := Sanitize.trace P tk
  rw [ct,rt,where_] at p
  have unused := counts.clear K hq pa ended hr idx p hs pad
  obtain ⟨e,ev⟩ := p.sent pa ended live unused (a := k/4) (b := k%4) (by omega) (by omega)
  rw [Nat.add_assoc _ (16*(k/4)),show 16*(k/4)+4*(k%4) = 4*k by omega] at ev
  refine W.stored U hq idx ?_ ?_ ev
  · have := At.payload_le C.capacity (C.slots j) 2
    omega
  have cap := (H.contract.valid.step j hj).2.1
  have end_ := (array_byte (p := 2) (c := C.capacity) (b := 4*k+3) (by decide) live
    (by change 4*k+3 < 32; omega)).2
  change At.array C.capacity (C.slots j) 2+(r*C.slots j+s)*32+(4*k+3) <
    At.array C.capacity (C.slots j) 3 at end_
  have bound : At.array C.capacity (C.slots j) 3 ≤ At.array C.capacity (C.slots j) 4 :=
    At.array_le (by decide) le_rfl
  rw [At.payload_end] at bound ⊢
  omega

end Lachesis.Dispatch.RowWrites
#print axioms Lachesis.Dispatch.RowWrites.padding
