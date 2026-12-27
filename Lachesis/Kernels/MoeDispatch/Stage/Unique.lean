import Kernels.MoeDispatch.Launch.Writer
import Kernels.MoeDispatch.Launch.Rows
import Kernels.MoeDispatch.Launch.Lanes
import Kernels.MoeDispatch.Send.Layout

/-! # The single producer of a return byte in a call

There are two ways to cover the array, never both. The direct grid
uses one vector per thread. The staging copy fixes the row by block
and uses up to four vectors per thread.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H} {t : S.Thread}
    {j q z i k : Nat} {e f : H.E}

namespace Stage

inductive Producer (H : History S C) (j q z : Nat) (e : H.E) : Prop
  | direct {t : S.Thread} (idx : t.1.val = launch j 3 q) (direct : C.direct j q = true)
      (store : H.Writer t (Expert.after (entry t.1.val) (C.slots j) (256*t.2.1.val+t.2.2.val)+5)
        q (At.contributions C.capacity+16*(256*t.2.1.val+t.2.2.val)) z e)
  | staged {t : S.Thread} (idx : t.1.val = launch j 4 q) (staged : C.direct j q = false)
      (a : Nat) (ha : a < if t.2.2.val < 128 then 4 else 3)
      (store : H.Writer t (readAt (after (entry t.1.val) t.2.1.val t.2.2.val) t.2.2.val a+2)
        q (At.contributions C.capacity+(t.2.1.val*rowBytes+16*t.2.2.val+4096*a)) z e)

theorem Producer.once (hq : q < 8) (a : Producer H j q z e) (b : Producer H j q z f) :
    e = f := by
  cases a with
  | @direct t it d h =>
    cases b with
    | staged _ s => simp [d] at s
    | @direct u iu _ g =>
      have ht := h.span
      have hu := g.span
      have tk : t.1.val/8%6 = 3 := by unfold launch at it; omega
      have uk : u.1.val/8%6 = 3 := by unfold launch at iu; omega
      obtain rfl := flat_ext (it.trans iu.symm) (H.expert_dims t tk).2 (H.expert_dims u uk).2
        (by omega)
      exact h.once g
  | @staged t it s v hv h =>
    cases b with
    | direct _ d => simp [d] at s
    | @staged u iu _ w hw g =>
      have ht := h.span
      have hu := g.span
      have tk : t.1.val/8%6 = 4 := by unfold launch at it; omega
      have uk : u.1.val/8%6 = 4 := by unfold launch at iu; omega
      obtain ⟨rfl,rfl⟩ := stage_ext (it.trans iu.symm) (H.stage_dims t tk).2 (H.stage_dims u uk).2 hv hw
        (by unfold rowBytes at *; omega)
      exact h.once g

private theorem expert (hq : q < 8) (idx : t.1.val = launch j 3 q)
    (acc : Expert.Access H t i k e) (wr : H.X.Writes e) (hit : H.X.In e (byte q z)) :
    Producer H j q z e := by
  have hk : t.1.val/8%6 = 3 := by unfold launch at idx; omega
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = q := by unfold launch at idx; omega
  subst j q
  cases acc with
  | input _ _ _ _ _ _ _ ev | source _ _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | send pa p b hb hi hk' ev =>
    subst i k
    by_cases direct : C.direct (t.1.val/48) (t.1.val%8) = true
    · apply Producer.direct idx direct
      have step := p.output_write
      rw [ite_eq_left direct,ite_eq_left direct] at ev step
      exact History.Writer.of_hit hq pa step hb ev hit
    have loc := H.tensor_at t.1 (i := 1) (p := 5) (by rw [hk]; simp [Calls.tensors,direct])
    rw [ite_eq_right direct,ite_eq_right direct] at ev
    rw [In,H.heap_own ev loc.memory] at hit
    obtain ⟨_,_,eq⟩ := AllReduce.globalBytes.mem.mp hit
    simp only [byte,Prod.mk.injEq,Loc.heap.injEq,localMem] at eq
    omega

private theorem copy_store (hq : q < 8) (idx : t.1.val = launch j 4 q)
    (lo : At.contributions C.capacity ≤ z)
    (acc : Access H t i k e) (wr : H.X.Writes e) (hit : H.X.In e (byte q z)) :
    Producer H j q z e := by
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = q := by unfold launch at idx; omega
  subst j q
  cases acc with
  | phase _ _ _ _ _ ev | count _ _ _ _ _ _ ev | source _ _ _ _ _ _ _ _ _ _ _ ev =>
    simp [Writes,acc?,ev,Op.writes] at wr
  | advance _ _ _ _ _ _ ev =>
    rw [In,H.heap_own ev (H.buffers_at t.1 hq).memory] at hit
    obtain ⟨_,_,eq⟩ := AllReduce.globalBytes.mem.mp hit
    simp only [byte,Prod.mk.injEq,Loc.heap.injEq] at eq
    have upper := At.combine_le C.capacity
    unfold At.combine at upper
    omega
  | send pa p staged live a ha b hb hi hk _ ev =>
    subst i k
    exact .staged idx staged a ha
      (History.Writer.of_hit hq pa (p.staged_write staged live ha) hb ev hit)

end Stage

theorem RowWrites.producer (W : RowWrites F) (hq : q < 8)
    (lo : At.contributions C.capacity ≤ z) (hi : z < At.size C.capacity)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte q z)) :
    Stage.Producer H (H.X.launchAt e/48) q z e := by
  obtain ⟨t,i,k,_,_,ev,rank,h⟩ := W.output hq lo hi wr ni hit
  rw [H.own_launch ev]
  rcases h with ⟨hk,acc⟩|⟨hk,acc⟩
  · exact Stage.expert hq (by unfold launch; omega) acc wr hit
  exact Stage.copy_store hq (by unfold launch; omega) lo acc wr hit

end Lachesis.Dispatch
