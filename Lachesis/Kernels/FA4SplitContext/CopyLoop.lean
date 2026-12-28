import Kernels.FA4SplitContext.CopyLoopEnd

/-! # Inner loop over the remaining key blocks

The kernel subtracts the iteration from the next lower block number.
The hand-off to the mailbox uses the ring state after two increments
per iteration and seven warp elections per pair.
-/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b h i j top more iter : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}

def issuePair (c : FA4SplitContext.Call) (k fk : KLaunch) (e : Env Reg (Option Nat × Loc))
    (winner : Fin 32) (x b h j r : Nat) :=
  beginKV e (shared x) winner 1219 j 24576 ++
  keys e winner c k x 1231 j r h ++
  beginKV e (shared x) winner 1272 (j+1) 16384 ++
  values e winner c k x 1281 fk b (j+1) r h

def moreKeys (c : FA4SplitContext.Call) (k fk : KLaunch) (e : Env Reg (Option Nat × Loc))
    (winner : Fin 32) (x b h top : Nat) : Nat → Nat → Nat → List (Entry (Option Nat × Loc))
  | 0,_,_ => []
  | r+1,j,iter =>
    issuePair c k fk e winner x b h j (c.k b + 64*(top-iter)) ++
      moreKeys c k fk e winner x b h top r (j+2) (iter+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem loop (H : History c S p f a) (ht : t.1.val = 1)
    (pick : (S.prog.env t).elected full = some winner)
    (hb : b < c.batch) (hh : h < 16)
    (bound : top ≤ 1024) (fit : more ≤ top+1) (size : more ≤ 1024)
    {r : Nat} (left : iter+r = more) (live : 0 < r)
    (next : Walk (S.prog.env t) n 1303 (m+7*r) (served c tid t.2.1.val b i (j+2*r)) tail) :
    Walk (S.prog.env t) (n+87*r) 1216 m (again c tid t.2.1.val b h i j top more iter)
      (moreKeys c p.ℓ f.ℓ (S.prog.env t) winner t.2.1.val b h top r j iter ++ tail) := by
  induction r generalizing j iter m with
  | zero => omega
  | succ r ih =>
    rw [moreKeys,issuePair,Nat.mul_succ,← Nat.add_assoc]
    simp only [List.append_assoc]
    refine open_key_loop H ht pick hb (by omega) bound ?_
    refine loop_key H ht pick hb hh bound ?_
    refine open_loop_value H ht pick ?_
    refine loop_value H ht pick hb hh bound ?_
    refine key_backedge (Tile.text H ht) (by omega) size ?_ ?_
    · intro done
      obtain rfl : r = 0 := by omega
      exact next
    · intro step
      refine ih (j:=j+2) (iter:=iter+1) (m:=m+7) (by omega) (by omega) ?_
      rw [show m+7+7*r=m+7*(r+1) by omega,show j+2+2*r=j+2*(r+1) by omega]
      exact next

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.loop
