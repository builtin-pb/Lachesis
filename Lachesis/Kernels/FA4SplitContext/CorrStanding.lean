import Kernels.FA4SplitContext.CorrPush
import Kernels.FA4SplitContext.CorrTranspose

/-! # The register bank after the first row of each stripe has been tested
The guards for rows 96 and 112 reuse the signed count from row 80. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows

variable {c : FA4SplitContext.Call} (B : Block c)

def standing (tid x u : Nat) (F : Nat → Final) (z : Packed) :=
  let lo := B.across tid x (F 0)
  let hi := (5196,B.rows.page tid 128)::raw1 (F 1) lo
  relayed u z ++ (if u=0 then lo else hi)

def carryRest (tid u j : Nat) : Regs :=
  if j<6 then [] else [(4651+652*u,B.rows.rest tid (128*u))]

def left (tid x u j : Nat) (F : Nat → Final) (z : Packed) :=
  B.carryRest tid u j ++ B.standing tid x u F z

def ceiling (u : Nat) := 4567+630*u

theorem inside (tid x u : Nat) (st : u=0 ∨ u=1) (F : Nat → Final) (z : Packed) :
    Below (ceiling u) (B.standing tid x u F z) := by
  let k := u
  rcases st with rfl|rfl
  all_goals exact below (ks:=B.standing tid x k F z) (b:=[]) (by simp [Below]) rfl

theorem select_sign {p f a : Launched} (K : Host c p f a) (stage : Nat) :
    AluOp.selp.apply [clip stage B.rows.count,0,1] = B.rows.take stage := by
  have ok := B.rows.chosen stage
  rw [B.sign_one K] at ok
  exact ok

theorem carry_sign {p f a : Launched} (K : Host c p f a) :
    (AluOp.setp .gt 32 true).apply [or32 (c.q B.b) B.m,4294967295] = 1 :=
  (signed_or (c.q B.b) B.m).trans (B.sign_one K)

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.inside
