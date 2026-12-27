import Kernels.AllReduce.Meet.Stages
import Kernels.AllReduce.Norm.BarRecords

/-! # Meeting order along a norm path

One table gives the two barrier positions and the five pairs of shuffle and add in each pass. The table is for a thread. Polling and the two branches around the second barrier may make these positions different for another thread. -/

namespace Lachesis.AllReduce.Norm
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {Q : H.Prefix t} {j r n x i m k a b : Nat}

def sendReg (a b k : Nat) := if k=0 then a else b+3*k-1
def stride (k : Nat) := 16 / 2^k

private theorem shuffle_at {R y} (hk : k < 5) :
    (i+2*k, exchange (S:=S) t (m+k) (stride k) (R (sendReg a b k)) (y k)) ∈
      shuffle (S:=S) t i m a b R y := by
  unfold shuffle
  interval_cases k
  · exact List.Mem.head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

namespace Plan

variable (N : Plan Q j r n x t.2.2.val)

def pos (m : Nat) : Nat :=
  let s := atSync t.2.2.val (N.saveAt+61+15)
  if m=0 then entry t.1.val+48
  else if m<6 then N.saveAt+61+5+2*(m-1)
  else if m=6 then s
  else afterSync t.2.2.val s+2*(m-7)

theorem pos_lt {l : Nat} (lt : m < l) : N.pos m < N.pos l := by
  have early : entry t.1.val+48 < N.saveAt := by
    have e := N.poll.le
    unfold afterArrival at e
    split_ifs at e <;> omega
  simp only [pos,afterSync,atSync]
  split_ifs <;> omega

theorem before (hm : m < 12) : N.pos m < gridAt t.2.2.val N.saveAt := by
  have h := N.pos_lt hm
  change N.pos m < afterSync t.2.2.val (atSync t.2.2.val (N.saveAt+61+15)) + 2*(12-7) at h
  unfold gridAt afterWarp
  omega

theorem first_at (hk : k < 5) :
    Q.recd (N.pos (1+k)) = exchange (S:=S) t (1+k) (stride k) (N.W (sendReg 95 280 k)) (N.sh k) := by
  have eq : N.pos (1+k) = N.saveAt+61+5+2*k := by simp only [pos]; split_ifs <;> omega
  rw [eq]
  apply (N.front.path.record _).2.2
  simp only [List.mem_append,warp]
  exact .inl (.inr (.inl (.inl (.inl (.inl (.inr (shuffle_at hk)))))))

theorem second_at (hk : k < 5) :
    Q.recd (N.pos (7+k)) = exchange (S:=S) t (7+k) (stride k) (N.W (sendReg 301 305 k)) (N.sh' k) := by
  have eq : N.pos (7+k) = afterSync t.2.2.val (atSync t.2.2.val (N.saveAt+61+15))+2*k := by
    simp only [pos]; split_ifs <;> omega
  rw [eq]
  apply (N.front.path.record _).2.2
  simp only [List.mem_append,warp]
  exact .inl (.inr (.inr (shuffle_at hk)))

theorem meeting (hm : m < 12) : ∃ v y, Meet.Stages (S:=S) t m v y (Q.recd (N.pos m)) := by
  rcases lt_trichotomy m 6 with lo|rfl|hi
  · cases m with
    | zero =>
      rw [show N.pos 0 = entry t.1.val+48 from rfl,N.count_record]
      exact ⟨_,_,Meet.barrier⟩
    | succ k =>
      rw [Nat.add_comm k 1,N.first_at (by omega)]
      exact ⟨_,_,Meet.exchange⟩
  · rw [show N.pos 6 = atSync t.2.2.val (N.saveAt+61+15) from rfl,N.sync_record rfl]
    exact ⟨_,_,Meet.barrier⟩
  · obtain ⟨k,rfl⟩ : ∃ k, m = 7+k := ⟨m-7,by omega⟩
    rw [N.second_at (by omega)]
    exact ⟨_,_,Meet.exchange⟩

end Plan
end Lachesis.AllReduce.Norm
