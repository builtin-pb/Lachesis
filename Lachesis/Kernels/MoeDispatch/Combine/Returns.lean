import Kernels.MoeDispatch.Stage.Order
import Kernels.MoeDispatch.Exchange.Heard
import Kernels.MoeDispatch.Combine.Regions
import Kernels.MoeDispatch.Combine.Access

/-! # Safety of reads from the return area -/

namespace Lachesis.Dispatch.Combine
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H} {t : S.Thread}
    {i k q z : Nat} {e : H.E}

def AfterBar (F : Flags H) : Prop :=
  ∀ {s r j : Nat} {t : S.Thread} {i k e y},
    s < 8 → r < 8 → t.1.val = launch j 5 r → H.X.ev e = .own t (t,i) k y →
    0 < H.barIndex t i → H.X.tcgen05 e = false → Heard F (2*j+1) s r e

private theorem before {off op}
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) off 4,op⟩))
    (hit : H.X.In e (byte q z)) (lo : At.contributions C.capacity ≤ z)
    (lt : off+4 ≤ At.combine C.capacity 8) : False := by
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  rw [In,H.heap_own ev (H.buffers_at t.1 hr).memory] at hit
  obtain ⟨_,_,eq⟩ := AllReduce.globalBytes.mem.mp hit
  simp only [byte,Prod.mk.injEq,Loc.heap.injEq] at eq
  have := At.combine_le C.capacity
  omega

private theorem pulling (_hc : t.1.val/8%6 = 5) (h : Access H t i k e)
    (rd : H.X.Reads e) (hit : H.X.In e (byte q z)) (lo : At.contributions C.capacity ≤ z) :
    0 < H.barIndex t i ∧
      ∃ fp v, H.X.ev e = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩) := by
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨_,hcap,hrows,_⟩ := H.contract.valid.step _ (H.contract.bound t.1)
  have limit := (hrows _ hr).trans hcap
  have ranks := At.ranks_le C.capacity
  have indices := At.indices_le C.capacity
  have payload := At.payload_le C.capacity C.capacity 4
  cases h with
  | phase _ _ _ ev => exact (before ev hit lo (by unfold At.combine; omega)).elim
  | poll lane _ _ ev => exact (before ev hit lo (by unfold At.combine; omega)).elim
  | rank lane row _ ev => exact (before ev hit lo (by unfold At.combine; omega)).elim
  | index lane row _ ev => exact (before ev hit lo (by unfold At.combine; omega)).elim
  | pull _ _ _ _ _ _ after ev =>
    exact ⟨after,_,_,ev⟩
  | signal _ _ _ _ ev | output _ _ _ _ ev => simp [Reads,acc?,ev,Op.reads] at rd

theorem return_safe (scope : H.PullOnly) (cov : H.Covers 5 (Access H))
    (R : RowWrites F) (U : Fences F)
    (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (heard : AfterBar F)
    (hq : q < 8) (lo : At.contributions C.capacity ≤ z) (hi : z < At.size C.capacity) :
    ¬H.X.RaceAt (byte q z) := by
  rintro ⟨w,e,ww,mem,ni,ne,wl,el,diff,weak,ab,ba,_⟩
  rcases mem with rd|wr
  · obtain ⟨t,i,k,hc,hg⟩ := scope hq lo hi ne rd el
    obtain ⟨past,_,_,ev⟩ := pulling hc (cov hc hg) rd el lo
    have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
    have idx : t.1.val = launch (t.1.val/48) 5 (t.1.val%8) := by unfold launch; omega
    have h := R.output_read hq lo hi ww ni wl U plansT hr idx ev
      (heard hq hr idx ev past (by simp [tcgen05,ev]))
    rcases le_or_gt (H.X.launchAt w/48) (t.1.val/48) with le|lt
    · exact ab (h.1 le).2
    exact ba (h.2 lt)
  exact (R.output_order hq lo hi ww ni wl wr ne el (ne_of_conflict ww ni diff weak)).elim ab ba

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.return_safe
