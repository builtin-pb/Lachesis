import Kernels.FA4SplitContext.MatrixProgressProbe

/-! # A signal immediately follows its election -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

structure Election (e : Env Reg Location) (x : Nat) (xs : List (Entry Location)) (i m off : Nat)
    : Prop where
  positive : 0< i
  meet : ∃ pc, xs[i-1]?=some (exchange e pc (fun _ => 0))
  send : ∃ pc, xs[i]?=some (signal pc x off)
  rank : meetings (xs.take (i-1))+1=m

namespace Election
variable {d' : Nat}

theorem earlier (pick : Election e x xs i m off) (lt : j< i) : meetings (xs.take j) < m := by
  have yes := Soft.meetings_mono xs (show j≤ i-1 by omega)
  rw [←pick.rank]
  exact Nat.lt_succ_of_le yes

theorem extend (pick : Election e x xs i m off) : Election e x (xs++ys) i m off := by
  obtain ⟨pos,⟨u,get⟩,⟨v,hit⟩,rank⟩ := pick
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  exact ⟨pos,⟨u,by rw [List.getElem?_append_left (by omega),get]⟩,
    ⟨v,by rw [List.getElem?_append_left bound,hit]⟩,by rw [List.take_append_of_le_length (by omega),rank]⟩

theorem lift (pick : Election e x ys i m off)
    (len : xs.length=j) (num : meetings xs=n) :
    Election e x (xs++ys) (j+i) (n+m) off := by
  obtain ⟨pos,⟨u,get⟩,⟨v,hit⟩,rank⟩ := pick
  have eq : j+i-1=xs.length+(i-1) := by omega
  refine ⟨by omega,⟨u,?_⟩,⟨v,?_⟩,?_⟩
  · rw [eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,get]
  · rw [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,hit]
  rw [eq,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
    W15.meetings_append,num,Nat.add_assoc,rank]

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

private theorem count : meetings (y :: xs) = y.meets + meetings xs := by
  simp only [meetings,List.map_cons,List.sum_cons]
private theorem keep :
    (y :: xs).take m = (if m=0 then [] else y :: xs.take (m-1)) := by
  cases m <;> rfl

private theorem one {g} : (exchange e pc g).meets=1 := rfl
private theorem grant : (signal pc x off).meets=0 := rfl
private theorem poll {fp : List Location} {odd} : (Tile.observe pc fp odd).meets=0 := rfl
private theorem fence {op} : (fenceAt (L:=Location) pc op).meets=0 := rfl
private theorem mma1 : (Matrix.score pc x k n m).meets=0 := rfl
private theorem mma2 {q} : (Matrix.sum pc x k n m q).meets=0 := rfl

local macro "count_votes" : tactic => `(tactic|
  simp (disch:=decide) only [keep,if_neg,if_pos,List.take_zero,count,one,grant,poll,fence,mma1,mma2,
    show meetings ([] : List (Entry Location))=0 from rfl,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,List.length_cons,List.length_nil])

private theorem loop (le : k≤j) (lt : j≤k+n)
    (pick : Election e x (Index.pair e x (k+n) j) i m off) :
    Election e x (rounds e e.lane x k k n) (62*(j-k)+i) (14*(j-k)+m) off := by
  induction n generalizing k with
  | zero =>
    obtain rfl : j=k := by omega
    simpa only [Index.pair,Nat.add_zero,if_true,Nat.sub_self,Nat.mul_zero,Nat.zero_add,rounds]
      using pick
  | succ n ih =>
    rw [rounds]
    rcases le.eq_or_lt with rfl|less
    · rw [Index.pair,if_neg (by omega)] at pick
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]
      exact pick.extend
    rw [show 62*(j-k)+i=62+(62*(j-(k+1))+i) by omega,
        show 14*(j-k)+m=14+(14*(j-(k+1))+m) by omega]
    rw [show k+(n+1)=k+1+n by omega] at pick
    refine (ih less (by omega) pick).lift ?_ ?_ <;>
      simp only [lower,upper,give,sums,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append] <;> count_votes

theorem pair (hj : j≤n) (pick : Election e x (Index.pair e x n j) i m off) :
    Election e x (visit e e.lane x 0 0 n) (40+62*j+i) (cursor j+m) off := by
  have rep := loop (k:=0) (j:=j) (n:=n) (Nat.zero_le _) (by omega) (by rw [Nat.zero_add];exact pick)
    (e:=e) (x:=x) (i:=i) (m:=m) (off:=off)
  rw [visit,Nat.add_assoc 40,cursor,Nat.add_assoc 8]
  refine rep.lift ?_ ?_ <;>
    simp only [initialScores,nextScores,give,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append] <;> count_votes

theorem score (e : Env Reg Location) (x : Nat) (hh : h<2) (hj : j≤n) :
    Election e x (visit e e.lane x 0 0 n) (Index.post h j) (scoreRank h j) (96+8*h) := by
  cases j with
  | zero =>
    simp only [Index.post,Index.q,scoreRank,visit,initialScores,nextScores,give,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append]
    interval_cases h
    · exact ⟨by decide,⟨1698,rfl⟩,⟨1701,rfl⟩,by count_votes⟩
    exact ⟨by decide,⟨1783,rfl⟩,⟨1786,rfl⟩,by count_votes⟩
  | succ j =>
    rw [show Index.post h (j+1)=40+62*j+(30+29*h) by
      rw [Index.post,Index.q,if_neg (by omega)];omega]
    rw [scoreRank,if_neg (by omega),Nat.add_sub_cancel,Nat.add_assoc (cursor j)]
    apply pair (by omega)
    rw [Index.pair,if_neg (by omega)]
    simp only [lower,upper,give,sums,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append]
    interval_cases h
    · exact ⟨by decide,⟨1932,rfl⟩,⟨1935,rfl⟩,by count_votes⟩
    exact ⟨by decide,⟨2044,rfl⟩,⟨2047,rfl⟩,by count_votes⟩

theorem ring (e : Env Reg Location) (x : Nat) (hk : k<2*(n+1)) :
    Election e x (visit e e.lane x 0 0 n) (giveKV n k) (releaseRank n k) (emptyOff k) := by
  have pos : k=0 ∨ (∃ j<n,k=2*j+1+1) ∨ (∃ j≤n,k=2*j+1) := by
    by_cases h : k=0
    · exact .inl h
    by_cases even : k%2=0
    · exact .inr (.inl ⟨k/2-1,by omega,by omega⟩)
    exact .inr (.inr ⟨k/2,by omega,by omega⟩)
  rcases pos with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · rw [giveKV,if_pos rfl,releaseRank,if_pos rfl]
    simp only [visit,initialScores,nextScores,give,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append]
    exact ⟨by decide,⟨1787,rfl⟩,⟨1790,rfl⟩,by count_votes;rfl⟩
  · rw [show giveKV n (2*j+1+1)=40+62*j+61 by simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> first | contradiction | omega,
      show releaseRank n (2*j+1+1)=cursor j+14 by unfold releaseRank cursor;split_ifs <;> first | contradiction | omega]
    apply pair hj.le
    rw [Index.pair,if_neg hj.ne]
    simp only [lower,upper,give,sums,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append]
    exact ⟨by decide,⟨2048,rfl⟩,⟨2051,rfl⟩,by count_votes⟩
  rw [show giveKV n (2*j+1)=40+62*j+(if j=n then 34 else 43) by simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> first | contradiction | omega,
    show releaseRank n (2*j+1)=cursor j+(if j=n then 12 else 11) by
      unfold releaseRank cursor;split_ifs <;> first | contradiction | omega]
  apply pair hj
  rcases hj.eq_or_lt with rfl|lt
  · simp only [Index.pair,lastPair,give,sums,if_pos rfl,if_true,only,List.cons_append,List.nil_append]
    exact ⟨by decide,⟨2141,rfl⟩,⟨2144,rfl⟩,by count_votes⟩
  simp only [Index.pair,if_neg lt.ne,lower,upper,give,sums,scores,products,List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,if_true,List.cons_append,List.nil_append]
  exact ⟨by decide,⟨1962,rfl⟩,⟨1965,rfl⟩,by count_votes⟩

theorem final_ (e : Env Reg Location) (x n : Nat) (hh : h<2) :
    Election e x (visit e e.lane x 0 0 n) (40+62*n+(19+13*h))
      (cursor n+(7+4*h)) (160+8*h) := by
  apply pair le_rfl
  simp only [Index.pair,lastPair,give,sums,if_pos rfl,if_true,only,List.cons_append,List.nil_append]
  interval_cases h
  · exact ⟨by decide,⟨2107,rfl⟩,⟨2110,rfl⟩,by count_votes⟩
  exact ⟨by decide,⟨2137,rfl⟩,⟨2140,rfl⟩,by count_votes⟩

end Election
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Election.ring
