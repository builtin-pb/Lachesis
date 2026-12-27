import Kernels.AllReduce.Push.Plan

/-! # Compose the seven parts of a push -/

namespace Lachesis.AllReduce.Push
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    (P : H.Prefix t)

set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

theorem trace (hp : t.1.val % 16 < 8) :
    let n := C.rows.getD (t.1.val/16) 0
    Nonempty (Plan P (t.1.val/16) (t.1.val%8) n (t.2.1.val%n) (t.2.1.val/n) t.2.2.val) := by
  let n := C.rows.getD (t.1.val/16) 0
  let r := t.1.val%8
  let x := t.2.1.val%n
  let y := t.2.1.val/n
  let u := t.2.2.val
  have h := H.push_text t hp
  have hl := H.contract.call t.1
  obtain ⟨hb,hu⟩ := H.push_dims t hp
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hn : n ≤ 2048 := (H.contract.bounds t.1).2
  have lo : 0 < n := lt_of_lt_of_le (by decide) (H.contract.bounds t.1).1
  have hx : x < n := Nat.mod_lt _ lo
  have hy : y < 7 := (Nat.div_lt_iff_lt_mul lo).mpr (by rw [Nat.mul_comm]; exact hb)
  have hx' := hx.trans_le hn
  have ent := P.push_entry hp
  have wait := to_grid H h hx' hy hu ent.resume
  have fence := publish h hx' hy wait
  obtain ⟨w,reads⟩ := read_turn H hl h hr hy hu fence.resume
  obtain ⟨v,z,early,late,shard⟩ := contribute H hl h hr hn hx hy hu reads.resume
  obtain ⟨first,notice⟩ := notified h hx hn hy hu shard.resume
  let L : Clear.Lane := ⟨C,r,n,x,y,u,w⟩
  have reg := hl.buffers_at (H.admits t.1) hr
  obtain ⟨mid,clr,a,ca,ma⟩ := Clear.sweep (L := L) (second := false) H h reg hn hx hy hu notice.resume
  obtain ⟨b,sums,q,sum,mb⟩ := reduce P hp (r := r) rfl hx' hy hu a.resume
  obtain ⟨last,clr',d,cd,md⟩ := Clear.sweep (L := L) (second := true) H h reg hn hx hy hu q.resume
  have tail := d.exit h rfl rfl
  have run := ((((((ent.join fence).join reads).join shard).join notice).join a).join q).join tail
  have ml := q.path.le.trans d.path.le
  refine ⟨w,v,z,first,mid,last,clr,sums,clr',early,a.path.le,ca,sum,cd,ml,?_,?_⟩
  · have entLe : entry t.1.val ≤ 2 := by unfold entry; split <;> decide
    have firstLe : afterFence (entry t.1.val+12) x y ≤ 18 := by unfold afterFence; split <;> omega
    have lastLe : z ≤ 78 := by exact late.trans (Nat.add_le_add_right firstLe 60)
    have endLe : afterSend C (w.shard x r (128*y+u)) z ≤ 94 := by unfold afterSend; split <;> omega
    change mid ≤ afterSend C (w.shard x r (128*y+u)) z+7+15+22*2^28 at ma
    omega
  · simp only [before,List.append_assoc] at run ⊢
    exact run

end Lachesis.AllReduce.Push
#print axioms Lachesis.AllReduce.Push.trace
