import Kernels.FA4SplitContext.CopyProgressRank

/-! # The credit and each of the following strips has its own election -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x h b pair lo hi j u d : Nat}
  {c : FA4SplitContext.Call} {k fk : KLaunch}

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

private theorem q_site {pc row base : Nat} (hd : d≤3) :
    Rank (beginQ e (shared x) e.lane pc u 0 ++ queries e e.lane c k x base u row h)
      (3+2*d) (d+1) := by
  simp only [beginQ,queries,byWinner,if_pos rfl,List.cons_append,List.nil_append]
  interval_cases d <;> exact ⟨rfl,Nat.lt_succ_self _⟩

private theorem v_site {pc row base : Nat} (hd : d≤2) :
    Rank (beginKV e (shared x) e.lane pc j 16384 ++ values e e.lane c k x base fk b j row h)
      (3+2*d) (d+1) := by
  simp only [beginKV,values,byWinner,if_pos rfl,List.cons_append,List.nil_append]
  interval_cases d <;> exact ⟨rfl,Nat.lt_succ_self _⟩

theorem q_rank (hu : u<2) (hd : d≤3) :
    Rank (copies e e.lane c k fk x b pair h 4294967295 lo hi)
      (Index.query u+(3+2*d)) (ask u+(d+1)) := by
  unfold copies
  apply Rank.append
  apply Rank.append
  apply Rank.append
  apply Rank.append
  interval_cases u
  · apply Rank.append
    apply Rank.append
    rw [List.append_assoc]
    apply Rank.add (l:=10) (r:=4) (q_site hd)
    all_goals simp only [keys,beginKV,byWinner,if_pos rfl,W15.meetings_append,List.length_append]
    all_goals rfl
  rw [List.append_assoc]
  apply Rank.add (l:=20) (r:=8) (q_site hd)
  all_goals simp only [keys,queries,beginKV,beginQ,byWinner,if_pos rfl,W15.meetings_append,
    List.length_append]
  all_goals rfl

theorem k_rank (ne : b≠4294967295) (hj : j≤hi-1-lo) (hd : d≤3) :
    Rank (copies e e.lane c k fk x b pair h 4294967295 lo hi)
      (Index.key j+(3+2*d)) (turn (2*j)+(d+1)) := by
  cases j with
  | zero =>
    simp only [copies,Index.key,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    interval_cases d <;> exact ⟨rfl,Nat.lt_succ_self _⟩
  | succ j =>
    rw [show turn (2*(j+1))=endAt (j+1) by unfold turn endAt;split <;> omega]
    apply later ne hj
    intro a r
    simp only [issuePair,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    interval_cases d <;> exact ⟨rfl,Nat.lt_succ_self _⟩

theorem v_rank (ne : b≠4294967295) (hj : j≤hi-1-lo) (hd : d≤2) :
    Rank (copies e e.lane c k fk x b pair h 4294967295 lo hi)
      (Index.value j+(3+2*d)) (turn (2*j+1)+(d+1)) := by
  cases j with
  | zero =>
    unfold copies
    apply Rank.append
    rw [List.append_assoc]
    apply Rank.add (l:=31) (r:=12) (v_site hd)
    all_goals simp only [keys,queries,beginKV,beginQ,byWinner,if_pos rfl,acquireAt,if_neg ne,
      W15.meetings_append,List.length_append,List.length_cons,List.length_nil]
    all_goals rfl
  | succ j =>
    rw [show turn (2*(j+1)+1)+(d+1)=endAt (j+1)+(4+(d+1)) by unfold turn endAt;split <;> omega,
      show Index.value (j+1)+(3+2*d)=Index.key (j+1)+(10+(3+2*d)) by
        rw [←Index.val_key,Index.value,Index.value];omega]
    apply later ne hj
    intro a r
    rw [issuePair,List.append_assoc]
    apply Rank.add (v_site hd)
    all_goals simp only [keys,beginKV,byWinner,if_pos rfl,W15.meetings_append,List.length_append]
    all_goals rfl

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.v_rank
