import Kernels.SparseAttention.SharedOFinal
import Kernels.SparseAttention.OutputPublication
import Kernels.SparseAttention.MmaProfileCommit

/-! # The stores of the shared output vectors and reads of the same bytes -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec Output

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas} {r I : Nat}
    {F : Soft.Family k H.runs c r I} {b h j v l n : Nat}
    {rd issue wr : H.E} {fp src : List Loc} {u : Val}

private theorem endWindow (O : Order H) (st : F.Stamped H.AtTick)
    (hb : b < 2) (hh : h < 64) {i : Nat} (lo : 0 < i)
    (hi : i < 4+4*period (F.thread b h) (F.lane b h).last.live) :
    Final H (F.thread b h) ((F.lane b h).output.pos i) (I+tiles k r-1) := by
  have valid := F.valid b hb h hh
  refine ⟨by rw [F.warp hb hh]; omega,_,valid.output.mono lo,
    Mma.tagged (st b hb h hh).output valid.outSites.wait rfl,?_⟩
  intro j op lt lj tag
  exact valid.outSites.noTick O.clock valid.output lt (lj.trans (valid.output.mono hi)) tag

theorem writer {loc : Loc} (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (st : F.Stamped H.AtTick) (hb : b < 2) (hh : h < 64) (hj : j < 4) (hv : v < 8)
    (ev : H.X.ev wr = .own (F.thread b h)
      (F.thread b h,writeAt (F.lane b h) (F.thread b h) j v) 0 (.acc ⟨fp,.write .weak n⟩))
    (hit : H.X.In wr loc) : let s := (I+tiles k r-1)%3
      ∃ z < 204800, loc = sm c z ∧
        sm c z ∈ Box.Head.out.bank c s (Output.strip b j) ∧
        Outgoing H c z wr (I+tiles k r-1) true := by
  have valid := F.valid _ hb _ hh
  have final : Final H (F.thread b h)
      (writeAt (F.lane b h) (F.thread b h) j v) (I+tiles k r-1) := by
    refine endWindow O st hb hh (by omega) ?_
    have := Nat.mul_le_mul_right (period (F.thread b h) (F.lane b h).last.live)
      (show j ≤ 3 by omega)
    unfold period at *
    omega
  obtain ⟨x,hx,_,eq⟩ := (valid.outSites.batches j hj).write v hv
  have atRun := valid.output.hit hx
  rw [eq] at atRun
  obtain ⟨wr',evt⟩ := Output.vector F he hb hj hh hv
  obtain rfl := CLC.one_own (H := H) ev evt atRun ⟨_,rfl⟩
  have inside := hit
  rw [In,Exec.fp,evt] at inside
  change loc ∈ smBytesAt c (dest ((I+tiles k r-1)%3) (64*b+h) j v) 16 at inside
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inside
  have bank := in_bank (c := c) (s := (I+tiles k r-1)%3) hb hj hh hv (List.mem_range.mp hz)
  obtain ⟨_,_,byte⟩ := send_byte hb hj bank
  have small : dest ((I+tiles k r-1)%3) (64*b+h) j v + z < 204800 := by
    have := byte.bounds
    omega
  exact ⟨_,small,rfl,bank,final.write O small ev hit⟩

theorem reader (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (st : F.Stamped H.AtTick) (hh : h < 64) (elect : elected (F.thread 0 h)) (hj : j < 4)
    (head : H.X.ev issue = .own (F.thread 0 h)
      (F.thread 0 h,sendAt (F.lane 0 h) (F.thread 0 h) j) 0 (.issue .bulkGroup))
    (ev : H.X.ev rd = .unit issue ⟨src,.read .weak (.feed .src) u⟩)
    {z : Nat} (hz : z < 204800)
    (hit : sm c z ∈ Box.Head.out.bank c ((I+tiles k r-1)%3) (Output.strip (wp (F.thread 0 h)) j)) :
    Outgoing H c z rd (I+tiles k r-1) false := by
  have valid := F.valid 0 (by decide) _ hh
  have wt : wp (F.thread 0 h) < 2 := by rw [F.warp (by decide) hh]; omega
  have final : Final H (F.thread 0 h)
      (sendAt (F.lane 0 h) (F.thread 0 h) j) (I+tiles k r-1) := by
    refine endWindow O st (by decide) hh (by omega) ?_
    have := Nat.mul_le_mul_right (period (F.thread 0 h) (F.lane 0 h).last.live)
      (show j ≤ 3 by omega)
    simp only [period,elects,sends,wt,elect,↓reduceIte,and_self] at this ⊢
    unfold extra
    split <;> omega
  apply final.read O hz head ev
  obtain ⟨x,_,atIssue,obs,_⟩ := ((valid.outSites.batches j hj).send wt elect).record valid.output
  rw [obs.effect] at atIssue
  obtain ⟨iss,r,cp,_,ez,ew,only,work⟩ := he.store_events atIssue
  obtain rfl := only _ _ head
  rcases work _ _ ev with rfl | rfl
  · rw [In,Exec.fp,ez,F.block 0 (by decide) h hh]
    exact hit
  · rw [ew] at ev
    cases ev

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.reader
