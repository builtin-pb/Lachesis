import Kernels.FA4SplitContext.MatrixCopy
import Kernels.FA4SplitContext.MatrixRow

/-! # Scalar Q, K and V words read by the score and value groups -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

open Strip (Moved Ready sources written zeroed)
open Partial (start high)
variable {g : Groups H} {L : Leader H B t}
open Partial (column)
variable (F : Frame H) (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (M : IssuedGroups L (i/128%2) g) (T : Strips H B t.2.1.val (i/128%2) g)
include F A M T

set_option maxHeartbeats 1200000 in
theorem Strips.row (tile : B.m=i/256) (valid : i<c.nq B.b) : RowInputs H B i g := by
  have hu : i/128%2<2 := by omega
  constructor
  · intro j hj d hd
    have read := (M.q j hj d hd).left
    have rd : H.X.Reads (g.qk j d).left := by rw [Exec.Reads,acc?,read];rfl
    obtain ⟨v,num⟩ := operand_number F read (by intros;unfold atByte queries;omega)
    refine ⟨v,num,?_⟩
    intro k hk
    obtain ⟨z,m,s,move,ready⟩ := T.query j hj d hd
    have a := move.element F A (Loader.query_box c _ B.hh hu (by omega))
      (r:=i%128) (e:=(16*d+k)%64) (i:=16*(i%128)+k)
      (by change _ < 128; omega) (by omega) ready rd num
      (fun _ hy => gotten read (query_byte _ (by omega) hk hy))
    have add : c.q B.b+B.m*256+128*(i/128%2)+i%128=c.q B.b+i := by omega
    rw [add,if_pos (H.contract.query_lt B.hb valid),
      show 64*(d/4)+(16*d+k)%64=16*d+k by omega] at a
    exact a
  · intro j hj d hd m hm key
    have read := (M.q j hj d hd).right
    have rd : H.X.Reads (g.qk j d).right := by rw [Exec.Reads,acc?,read];rfl
    obtain ⟨v,num⟩ := operand_number F read (by intros;unfold atByte buffer;omega)
    refine ⟨v,num,?_⟩
    intro k hk
    obtain ⟨z,mem,s,move,ready⟩ := T.key j hj d hd
    have a := move.element F A (Loader.key_box c _ _ B.hh (by omega))
      (r:=m) (e:=(16*d+k)%64) (i:=16*m+k) hm (by omega) ready rd num
      (fun _ hy => gotten read (key_byte _ hm hk hy))
    have end_ : c.k (B.b+1) ≤ c.keys := (H.contract.prefix_mono B.hb le_rfl).2
    unfold Call.nk at key
    rw [Nat.add_assoc (c.k B.b),if_pos (by omega),
      show 64*(d/4)+(16*d+k)%64=16*d+k by omega] at a
    exact a
  intro j hj d hd e he
  have read := (M.v j hj d hd).right
  have rd : H.X.Reads (g.pv j d).right := by rw [Exec.Reads,acc?,read];rfl
  obtain ⟨v,num⟩ := operand_number F read (by intros;unfold atByte buffer;omega)
  refine ⟨v,num,?_⟩
  intro k hk
  obtain ⟨z,m,s,move,ready⟩ := T.value j hj d hd (e/64) (by omega)
  have a := move.element F A (Loader.value_box H.contract _ _ B.hb B.hh (by omega))
    (r:=16*d+k) (e:=e%64) (i:=16*e+k) (by change _ < 64;omega) (by omega)
    ready rd num (fun _ hy => gotten read (value_byte _ he hk hy))
  rw [Nat.add_assoc (c.k B.b),Nat.div_add_mod] at a
  rw [a,column,Call.nk]
  split_ifs <;> first | rfl | omega

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Strips.row
