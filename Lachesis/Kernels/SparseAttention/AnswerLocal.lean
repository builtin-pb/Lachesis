import Kernels.SparseAttention.AnswerRow

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {i j p u a : Nat}

theorem notices_gather (k : KLaunch) (u r p i j : Nat) :
    notices (gather k u r p i j) = [] := by
  have low (ys : List Point) : notices (wait (time i+101) (229464+8*(i%3)) (i/3) :: ys) = notices ys := by
    have empty : notices [wait (time i+101) (229464+8*(i%3)) (i/3)] = [] := by
      apply notices_low
      simp [wait,Kind.op,MbOp.offset];omega
    rw [← List.singleton_append,notices_append,empty,List.nil_append]
  rw [gather,notices_append,notices_append,low,notices_credit _ _ _ _ _ _ (by decide),
    notices_credit _ _ _ _ _ _ (by decide),List.append_nil,List.append_nil]
  apply notices_low
  split_ifs <;> simp [wait,Kind.op,MbOp.offset] <;> omega

theorem notices_elected (k : KLaunch) (u : Nat) (z : Job) :
    notices (electedGather k u z) = [] := by
  simp only [electedGather,notices_append,notices_flat,notices_gather]
  simp
  constructor <;> apply notices_low
  · split <;> simp [wait,Kind.op,MbOp.offset]
  · simp [give,Kind.op,MbOp.offset]

theorem notices_turn (p i j : Nat) : notices (turn p i j) = [] := by
  apply notices_low
  unfold turn score
  split_ifs <;> simp [product,give,wait,Kind.op,MbOp.offset] <;> omega

theorem notices_query (p i : Nat) : notices (query p i) = [] := by
  apply notices_low
  simp [query,give,wait,Kind.op,MbOp.offset]
  rintro a (⟨_,_,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [Kind.op,MbOp.offset]

theorem notices_product (i a : Nat) : notices (product i a) = [] := by
  apply notices_low
  simp [product,give,wait,Kind.op,MbOp.offset] <;> omega

theorem notices_mask (u i : Nat) : notices (mask u i) = [] := by
  apply notices_low
  simp [mask,give,wait,Kind.op,MbOp.offset] <;> omega

theorem notices_rotate (u p i j : Nat) : notices (rotary u p i j) = [] := by
  apply notices_low
  unfold rotary
  split_ifs <;> simp [give,wait,Kind.op,MbOp.offset]

theorem notices_soft (t : Thread k) (z : Job) :
    (softTicks t z).filter clc = notices (reply k t.2 z) := by
  simp only [softTicks,List.filter_append,List.filter_flatMap,← show ∀ ps, notices ps =
    (ops ps).filter clc from fun _ => rfl,notices_before,List.flatMap_nil]
  simp [clc,MbOp.offset,show ¬229624 ≤ 229464+8*((z.endTile k-1)%3) by omega]

end Lachesis.SparseAttention.Progress
