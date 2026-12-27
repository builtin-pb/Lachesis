import Kernels.SparseAttention.AnswerLocal
import Kernels.SparseAttention.AnswerPhase

/-! # Each row advances the reader's clock once -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i n m r p : Nat} {op : MbOp} {z : Job}

def packet (t : Thread k) (n : Nat) : List MbOp :=
  let tail := [MbOp.wait 229624 (n+1),.arrive 229632 n (CLC.chair t)]
  if wp t = 9 ∧ ln t = 8 then
    [.wait 229632 n,.arrive 229624 n 1,.arrive 229624 n 0] ++ tail
  else tail

private theorem notices_call (i : Nat) (ps : List Point) :
    notices (call i :: ps) = notices ps := rfl

private theorem notices_reply (k : KLaunch) (u : Nat) (z : Job) :
    notices (reply k u z) = [.wait 229624 (z.p+1),.arrive 229632 z.p u] := by
  simp [notices,ops,reply,give,wait,Kind.op,clc,MbOp.offset]

private theorem notices_issuer (k : KLaunch) (z : Job) :
    notices (issuer k z) = notices (reply k 256 z) := by
  simp only [issuer,notices_append,notices_query,notices_flat,notices_turn,notices_product]
  simp

private theorem notices_gathers (t : Thread k) (z : Job) :
    notices (gathers t z) = notices (reply k t.2 z) := by
  unfold gathers
  split <;> simp only [notices_append,notices_call,notices_elected,List.nil_append]
  rfl

theorem row_packet (hr : Shield.Reader t) (z : Job) :
    (rowTicks t z).filter clc = packet t z.p := by
  unfold rowTicks
  split
  · rw [notices_soft,notices_reply]
    simp [packet,CLC.chair,show wp t ≠ 9 by omega,show wp t < 8 by omega]
  split
  · change notices (gathers t z) = _
    rw [notices_gathers,notices_reply]
    simp [packet,CLC.chair,show wp t ≠ 9 by omega,show wp t < 8 by omega]
  unfold Shield.Reader at hr
  split
  · rename_i hw
    split
    · have e : notices (masks k (ln t) z) = notices (reply k (257+ln t) z) := by
        simp only [masks,notices_append,notices_flat,notices_mask]
        simp
      change notices (masks ..) = _
      rw [e,notices_reply]
      simp [packet,CLC.chair,hw,show ln t ≠ 8 by omega]
    · have hl : ln t = 8 := by omega
      rw [ite_eq_left hl]
      simp only [packet,hw,hl,CLC.chair]
      rfl
  split
  · rename_i hw
    have he : elected t := by rcases hr with h|h|h|h <;> first | omega | exact h.2
    rw [ite_eq_left he]
    change notices (issuer ..) = _
    rw [notices_issuer,notices_reply]
    simp [packet,CLC.chair,hw]
  have e : notices (rotaries k (t.2.val-320) z) = notices (reply k (266+(t.2.val-320)) z) := by
    simp only [rotaries,notices_append,notices_flat,notices_rotate]
    simp
  change notices (rotaries ..) = _
  rw [e,notices_reply]
  unfold packet CLC.chair
  split_ifs <;> first | omega | rfl
