import Kernels.FA4SplitContext.CorrCap

/-! # The branch predicate tests the number of rows after the lane offset -/
namespace Lachesis.FA4SplitContext.Corr
open Flow

set_option maxHeartbeats 500000
set_option maxRecDepth 2400

def allowance (stage p m x : Nat) :=
  if nonneg p m then clip stage x else 0

def left (stage p m x lane : Nat) :=
  ofInt 32 ((allowance stage p m x : Int)-lane)

private theorem raw (a lane : Nat) (ha : a ≤ 128) (hl : lane < 16) :
    toInt 32 (ofInt 32 ((a : Int)-lane)) = (a : Int)-lane := by
  unfold toInt ofInt
  split <;> omega

private theorem lower (a lane off : Nat) (ha : a ≤ 128) (hl : lane < 16) (ho : off ≤ 112)
    (pass : ¬ toInt 32 (ofInt 32 ((a : Int)-lane)) < toInt 32 (off+1)) :
    off+lane < a := by
  rw [raw a lane ha hl,toInt_small (show off+1 < 2^31 by omega)] at pass
  omega

private theorem permitted {a stage off lane : Nat} {bound : Int}
    (lt : off+lane < a) (ok : 0 < a → (a : Int) + stage ≤ bound) :
    ((stage+off+lane : Nat) : Int) < bound := by
  have := ok (by omega)
  omega

private theorem enough {stage x : Nat} (st : stage = 0 ∨ stage = 128) :
    0 < clip stage x → (clip stage x : Int)+stage ≤ toInt 64 x := by
  unfold clip
  rcases st with rfl|rfl
  · rw [if_pos rfl,Nat.cast_zero,Int.add_zero]
    exact (clip0 x).2
  have hx := (clip128 x).2
  have he : ((128:Nat) : Int) = 128 := by rfl
  rw [if_neg (by decide : ¬(128:Nat)=0)]
  exact fun h => (congrArg (fun a : Int => (capNext x : Int)+a) he).trans_le (hx h)

theorem guard_pass {p m x stage lane off : Nat}
    (st : stage = 0 ∨ stage = 128) (hl : lane < 16) (ho : off ≤ 112)
    (pass : ¬ toInt 32 (left stage p m x lane) < toInt 32 (off+1)) :
    nonneg p m ∧ ((stage+off+lane : Nat) : Int) < toInt 64 x := by
  have count : allowance stage p m x ≤ 128 := by
    unfold allowance
    split
    · exact clip_count _ _
    exact Nat.zero_le _
  have room := lower (allowance stage p m x) _ _ count hl ho pass
  unfold allowance at room
  split at room
  · exact ⟨by assumption,permitted room (enough st)⟩
  exact (Nat.not_lt_zero _ room).elim

end Lachesis.FA4SplitContext.Corr
