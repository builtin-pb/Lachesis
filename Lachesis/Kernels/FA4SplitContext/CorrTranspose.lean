import Kernels.FA4SplitContext.CorrRelay
import Kernels.FA4SplitContext.CorrRegisters
import Kernels.FA4SplitContext.CorrInfo
import Kernels.FA4SplitContext.CorrActual

/-! # Lane routing on the two sides of barrier 1 -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows

variable {c : FA4SplitContext.Call} (B : Block c)

def prior (tid x : Nat) := base c tid x B.b B.m B.h B.s

def across (tid x : Nat) (F : Final) :=
  nextHalf F (B.prior tid x) (B.rows.partBase tid) (limit c.queries (c.q B.b) (c.nq B.b))

def inlet (tid x u : Nat) (F : Nat → Final) :=
  let old := if u=0 then raw0 (F 0) (B.prior tid x) else raw1 (F 1) (B.across tid x (F 0))
  late u B.m (c.q B.b) ++ carry u tid (c.nk B.b) B.m (c.q B.b) old

def routed (tid u : Nat) : Regs :=
  [(4486+652*u,dest tid u),(4476+653*u,bank tid)] ++ (if u=0 then [(4477,col tid)] else [])

def arrived (tid x u : Nat) (F : Nat → Final) (z : Packed) :=
  relayed u z ++ (routed tid u ++ B.inlet tid x u F)

variable {S : Launches} {t : S.Thread} {p f a : Launched} {n m : Nat}
  {tail : List (Entry (Option Nat × Loc))}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
theorem transpose (u : Nat) (st : u=0 ∨ u=1) (F : Nat → Final) (z : Packed)
    (next : Walk (S.prog.env t) n (4484+606*u) m (B.arrived t.2.2.val t.2.1.val u F z) tail) :
    Walk (S.prog.env t) (n+(40-u)) (4444+607*u) m (B.inlet t.2.2.val t.2.1.val u F)
      (preloads t.2.1.val t.2.2.val u z ++ tail) := by
  let tid := t.2.2.val
  have code := Tile.text H ht
  have lim : tid<512 := (limits H ht).2
  have addr := (gathered (u:=u) (by omega) lim).1
  let k := u
  have low : Below (4475+653*u) (B.inlet tid t.2.1.val u F) := by
    rcases st with rfl|rfl
    all_goals exact below (ks:=B.inlet tid t.2.1.val k F) (b:=[]) (by simp [Below]) rfl
  have follow := relay H ht u st z (b:=routed tid u ++ B.inlet tid t.2.1.val u F)
    (by rcases st with rfl|rfl <;> rfl) next
  rcases st with rfl|rfl
  all_goals
    refine Go.alu code rfl rfl rfl rfl rfl (mask lim) ?_
    refine Go.alu code rfl rfl rfl rfl rfl (shr8 tid) ?_
    try refine Go.alu (w:=col tid) code rfl rfl rfl rfl rfl (by rw [by4 lim,mask28 lim]) ?_
    iterate 8 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl addr ?_
    refine trimMany (12-k) low rfl rfl ?_ follow
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.transpose
