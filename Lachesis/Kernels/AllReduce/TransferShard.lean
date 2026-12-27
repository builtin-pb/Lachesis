import Kernels.AllReduce.Slot.Site
import Kernels.AllReduce.TensorShape
import Kernels.AllReduce.CountPush
import Kernels.AllReduce.CountPosition

/-! # The four source words of a unicast -/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
    {t : S.Thread} {d i : ℕ}

def atShard (C : Calls) (t : S.Thread) : ℕ :=
  Push.turnAt t.1.val (row (S:=S) C t) (t.2.1.val / rows (S:=S) C t)+23

theorem shard_at (hp : t.1.val%16 < 8) :
    let i := atShard (S:=S) C t
    let rc := readVec (heapVec t.1.val 9 (14336*row (S:=S) C t + 16*lane (S:=S) C t) 4 4)
      .weak (B.plan t hp).v.told
    i < (B.plan t hp).last+1 ∧ (A.path t).recd i = rc := by
  apply fun m => ((B.plan t hp).walk.path.record m).2
  simp only [Push.before,List.mem_append]
  left; left; left; left; left; left; right
  exact .tail _ (.tail _ (.head _))

include A in
theorem shard_tensor {x : H.E} {v}
    (hp : t.1.val%16 < 8) (hd : d < 4)
    (ev : H.X.ev x = .own t (t,atShard (S:=S) C t) 0 (.acc ⟨heapBytes t.1.val 9
      (14336*row (S:=S) C t + 16*lane (S:=S) C t + 4*d) 4,.read .weak .ret v⟩)) :
    H.TensorRead (t.1.val/16) (t.1.val%8) .shard
      (14336*row (S:=S) C t + 16*lane (S:=S) C t + 4*d) 4 x := by
  obtain ⟨hx,_,_,_,hu⟩ := dims H hp
  have lt : entry t.1.val+11 < atShard (S:=S) C t := by
    unfold atShard Push.turnAt Push.afterFence
    split <;> omega
  obtain ⟨g,hg⟩ := A.prior ev lt (n:=0) (j:=0) (f:=.asyncWait .grid) (by rw [(A.push t hp).1]; rfl)
  exact .shard (by omega) (by unfold push; omega)
    (by unfold rows at hx; simp only [Arr.size]; omega)
    ⟨g,t,_,_,hg,.inl (H.po hg ev (.inl lt))⟩ ev

theorem shard_read {e : H.E} {q k} (hp : t.1.val%16 < 8)
    (exit : H.X.ev e = .own t q k .exit) (hd : d < 4) :
    ∃ a, H.TensorRead (t.1.val/16) (t.1.val%8) .shard
      (14336*row (S:=S) C t + 16*lane (S:=S) C t + 4*d) 4 a ∧
      Loaded 4 (H.X.rv a) ((B.plan t hp).v.get d) := by
  have pr := (H.exit_last exit).1
  obtain ⟨i,rfl,_,len,_⟩ := H.exit_pos exit
  have le := (A.path t).exit_at_end (A.aligned t) exit (B.plan t hp).walk
  have eq := (A.path t).whole (A.aligned t) pr
  obtain ⟨lt,rc⟩ := B.shard_at hp
  have hit : Record.Has (readVec (heapVec t.1.val 9 (14336*row (S:=S) C t + 16*lane (S:=S) C t) 4 4)
      .weak (B.plan t hp).v.told) 0 (.acc ⟨heapBytes t.1.val 9
      (14336*row (S:=S) C t + 16*lane (S:=S) C t + 4*d) 4,.read .weak .ret ((B.plan t hp).v.told.own d)⟩) := by
    refine ⟨d,?_⟩
    interval_cases d <;> rfl
  obtain ⟨_,hy⟩ := (A.path t).event (by omega) rc hit
  obtain ⟨a,ha⟩ := pr hy
  exact ⟨a,shard_tensor (A:=A) hp hd ha,by rw [rv,acc?,ha]; exact Val.loads _ _ _⟩

end Lachesis.AllReduce.History.Buffers
