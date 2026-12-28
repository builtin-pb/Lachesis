import Kernels.FA4SplitContext.MatrixIndexValue
import Kernels.FA4SplitContext.MatrixIndexScore

/-! # Full and empty operations in warp 12

The slot number is the ordinal in K₀,V₀,K₁,V₁,… . A regular pair uses Vⱼ
and Kⱼ₊₁. The last pair uses just V and issues two extra releases. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
variable {x u n j k d : Nat}

def takeKV (n k : Nat) :=
  if k=0 then 1 else if k%2=0 then 40+62*(k/2-1)+13
  else 40+62*(k/2)+(if k/2=n then 5 else 0)

def giveKV (n k : Nat) :=
  if k=0 then 39 else if k%2=0 then 40+62*(k/2-1)+61
  else 40+62*(k/2)+(if k/2=n then 34 else 43)

theorem takeKV_mono (n : Nat) : StrictMono (takeKV n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [takeKV,Nat.succ_ne_zero,if_false]
  split_ifs <;> first | contradiction | omega

theorem giveKV_mono (n : Nat) : StrictMono (giveKV n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [giveKV,Nat.succ_ne_zero,if_false]
  split_ifs <;> first | contradiction | omega

theorem take_give (n k : Nat) : takeKV n k < giveKV n k := by
  unfold takeKV giveKV
  split_ifs <;> first | contradiction | omega

theorem take_score (n : Nat) (hu : u<2) :
    takeKV n (2*j) < q u j 0 - 1 := by
  unfold takeKV q
  split_ifs <;> first | contradiction | omega

theorem score_give (n : Nat) (hu : u<2) (hd : d<12) :
    q u j d < giveKV n (2*j) := by
  unfold giveKV q
  split_ifs <;> first | contradiction | omega

theorem take_value (hu : u<2) :
    takeKV n (2*j+1) < after n u j false := by
  simp only [takeKV,after,start,Bool.false_eq_true,if_false]
  split_ifs <;> first | contradiction | omega

theorem value_give (hu : u<2) (hd : d<4) :
    v n u j d < giveKV n (2*j+1) := by
  simp only [giveKV,v,start,Nat.succ_ne_zero,if_false]
  split_ifs <;> first | contradiction | omega

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem score_fence (e : Env Reg Location) (x : Nat) (hu : u<2) (hj : j≤n) :
    ∃ pc, (visit e e.lane x 0 0 n)[q u j 0-1]?=some (fenceAt pc .tcAfter) := by
  cases j with
  | zero =>
    refine ⟨1685+85*u,?_⟩
    simp only [q,if_pos rfl,visit,initialScores,nextScores,give,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append]
    interval_cases u <;> rfl
  | succ j =>
    refine ⟨1919+112*u,?_⟩
    rw [show q u (j+1) 0-1=40+62*j+(16+29*u) by rw [q,if_neg (by omega)];omega]
    apply in_pair (by omega)
    simp only [pair,if_neg (show j≠n by omega),lower,upper,give,sums,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append]
    interval_cases u <;> rfl

private theorem split_slot (hk : k<2*(n+1)) :
    k=0 ∨ (∃ j<n, k=2*j+1+1) ∨ (∃ j≤n, k=2*j+1) := by
  rcases k with (_|k)
  · exact .inl rfl
  by_cases h : k%2=0
  · exact .inr (.inr ⟨k/2,by omega,by omega⟩)
  exact .inr (.inl ⟨k/2,by omega,by omega⟩)

theorem exchange_at (e : Env Reg Location) (x : Nat) (hk : k<2*(n+1)) :
    (∃ pc, (visit e e.lane x 0 0 n)[takeKV n k]?=
        some (observe pc (shared x (fullOff k) 8) (Phase.odd .parity (consumer k)))) ∧
    (∃ pc, (visit e e.lane x 0 0 n)[giveKV n k]?=some (signal pc x (emptyOff k))) := by
  rcases split_slot hk with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · refine ⟨⟨1612,?_⟩,⟨1790,?_⟩⟩ <;>
      simp only [visit,initialScores,nextScores,give,scores,products,
        List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
        List.cons_append,List.nil_append] <;> rfl
  · rw [show takeKV n (2*j+1+1)=40+62*j+13 by simp only [takeKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega,
        show giveKV n (2*j+1+1)=40+62*j+61 by simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega]
    refine ⟨⟨1847,in_pair hj.le ?_⟩,⟨2051,in_pair hj.le ?_⟩⟩ <;>
      simp only [pair,if_neg hj.ne,lower,upper,give,sums,scores,products,
        List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
        List.cons_append,List.nil_append] <;> rfl
  rw [show takeKV n (2*j+1)=40+62*j+(if j=n then 5 else 0) by simp only [takeKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega,
      show giveKV n (2*j+1)=40+62*j+(if j=n then 34 else 43) by simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega]
  refine ⟨⟨if j=n then 2074 else 1806,in_pair hj ?_⟩,
    ⟨if j=n then 2144 else 1965,in_pair hj ?_⟩⟩ <;>
    by_cases h : j=n <;>
      simp only [pair,h,if_false,if_true,if_pos rfl,lastPair,lower,upper,give,sums,scores,products,
        List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,
        List.cons_append,List.nil_append] <;> rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.exchange_at
