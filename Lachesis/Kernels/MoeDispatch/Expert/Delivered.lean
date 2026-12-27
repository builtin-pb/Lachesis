import Kernels.MoeDispatch.Sanitize.Order
import Kernels.MoeDispatch.Expert.Trace
import Kernels.MoeDispatch.Launch.Delivered
import Kernels.MoeDispatch.Launch.Latest

/-! # Receiver of an arbitrary delivered byte

Every active payload vector has a reader in the expert grid. The unique
dispatch store is the reader's source because the sanitizer skips the
slot and later grids cannot reuse the byte until the read is over.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {j r q s p b i z v : Nat} {e : H.E} {n : Nat → Nat}

private theorem Expert.received
    (plans : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (exits : ∀ t : S.Thread, t.1.val = launch j 3 q → ∃ a k e, H.X.ev e = .own t a k .exit)
    (hj : j < C.count) (hq : q < 8)
    (lo : At.payload C.capacity ≤ z) (hi : z < At.array C.capacity (C.slots j) 4) :
    ∃ t : S.Thread, ∃ i u e, t.1.val = launch j 3 q ∧
      (∃ fp, H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret u⟩)) ∧
      H.X.In e (byte q z) := by
  rw [At.payload_end] at hi
  let x := z-At.payload C.capacity
  have active : x/16 < 8*C.slots j*widths.sum/16 := by
    change x/16 < 8*C.slots j*7456/16
    unfold x
    omega
  have hv : x/16 < 896*(8*C.slots j) := by unfold x; omega
  obtain ⟨t,idx,where_⟩ := H.contract.expert_lane hj hq hv
  have tk : t.1.val/8%6 = 3 := by unfold launch at idx; omega
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = q := by unfold launch at idx; omega
  obtain ⟨P,pa⟩ := plans t tk
  obtain ⟨a⟩ := Expert.trace P tk
  rw [ct,rt,where_] at a
  obtain ⟨f,ev⟩ := a.received_at pa (exits t idx) active (b := x%16/4) (by omega)
  refine ⟨t,_,_,f,idx,⟨_,ev⟩,?_⟩
  rw [In,H.heap_own ev (H.buffers_at t.1 hq).memory]
  refine AllReduce.globalBytes.mem.mpr ⟨x%4,by omega,?_⟩
  simp [byte]
  unfold x
  omega

theorem RowWrites.delivered (W : RowWrites F) (U : Fences F) (K : Exchange.Clock H)
    (plans : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (exits : ∀ t : S.Thread, t.1.val = launch j 3 q → ∃ a k e, H.X.ev e = .own t a k .exit)
    (counts : CountReads H j q n)
    (hj : j < C.count) (hq : q < 8) (hr : r < 8) (hs : s < n r) (hp : p < 4) (hb : b < width p)
    (cta : H.X.ctaOf e = (launch j 1 r,i)) (ni : ¬H.X.IsInit e)
    (put : puts H.X e q (At.array C.capacity (C.slots j) p+(r*C.slots j+s)*width p+b) v)
    (single : ∀ f, H.X.Writes f →
      H.X.In f (byte q (At.array C.capacity (C.slots j) p+(r*C.slots j+s)*width p+b)) →
      ¬H.X.IsInit f → (∃ u < 8, H.X.launchAt f = launch j 1 u) → f = e) :
    Dispatch.delivered H.X j r i q (At.array C.capacity (C.slots j) p+(r*C.slots j+s)*width p+b) v := by
  have live := (ticket_row hr (hs.trans_le (counts.bound _ hr))).1
  obtain ⟨lo,upper⟩ := array_byte (c := C.capacity) hp live hb
  have high := upper.trans_le (At.array_le hp (show 4 ≤ 4 by decide))
  obtain ⟨t,_,_,u,idx,⟨_,ev⟩,hit⟩ := Expert.received plans exits hj hq lo high
  have hi := high.trans_le (show At.array C.capacity (C.slots j) 4 ≤
      At.array C.capacity C.capacity 4 by
    have cap := (H.contract.valid.step j hj).2.1
    rw [At.payload_end,At.payload_end]; omega)
  have mem : H.X.In e (byte q (At.array C.capacity (C.slots j) p+(r*C.slots j+s)*width p+b)) := by
    obtain ⟨_,_,pos,_⟩ := put
    exact List.mem_of_getElem? pos
  have at_ : H.X.launchAt e = launch j 1 r := by
    obtain ⟨_,_,_,_,_,_,hl,_⟩ := H.graph
    rw [launchAt,cluOf,cta,hl]; rfl
  obtain ⟨ne,cause⟩ := (W.input_read U hq lo hi put.1 ni mem idx ev).1
    (by unfold launch at at_; omega)
  refine ⟨e,cta,ni,put,single,u,(H.own_launch ev).trans idx,?_,cause⟩
  refine H.latest (by simp [Reads,acc?,ev,Op.reads]) hit put ni ne cause ?_
  intro f wr nf hf
  rcases lt_trichotomy (H.X.launchAt f/48) j with lt|eq|gt
  · rcases W.input_le U hq lo hi wr nf hf put.1 ni mem
        (by unfold launch at at_; omega) (by unfold launch at at_; omega) with h|h
    · exact .inl h
    exact .inr (.inl h)
  · obtain ⟨a,_,_,_,_,he,h⟩ := W.input hq lo hi wr nf hf
    rw [H.own_launch he] at eq
    rcases h with ⟨hk,_⟩|⟨hk,rank,acc⟩
    · exact .inl (single f wr hf nf ⟨a.1.val%8,by omega,by rw [H.own_launch he]; unfold launch; omega⟩)
    exact (Sanitize.no_live K counts hq hr hs hp hb (by unfold launch; omega) acc wr hf).elim
  exact .inr (.inr ((W.input_read U hq lo hi wr nf hf idx ev).2 gt))

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.RowWrites.delivered
