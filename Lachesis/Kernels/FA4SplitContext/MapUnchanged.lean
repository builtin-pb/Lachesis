import Kernels.FA4SplitContext.MapBlank

/-! # From individual actions to the whole copy loop -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Strip
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    {x m i b n h j pc top pair lo hi prev : Nat} {e : Env Reg Location}
    {k fk : KLaunch} {winner : Fin 32} {ys zs : List (Entry Location)}

namespace Unchanged

theorem nil : Unchanged [] := by simp [Unchanged]

theorem cons {s} : Unchanged (s :: ys) ↔ Blank s ∧ Unchanged ys := by
  simp [Unchanged]

theorem append : Unchanged (ys ++ zs) ↔ Unchanged ys ∧ Unchanged zs :=
  List.forall_mem_append

theorem elected {s} (h : Blank s) : Unchanged (byWinner e winner pc s) := by
  unfold byWinner
  split <;> simp [cons,h,nil,Blank.meeting]

theorem loop : Unchanged (moreKeys c k fk e winner x b h top n j i) := by
  induction n generalizing j i with
  | zero => exact nil
  | succ n ih =>
    rw [moreKeys,append]
    refine ⟨?_,ih⟩
    simp only [issuePair,beginKV,keys,values,cons,append,Blank.wait,elected Blank.arrive,
      elected Blank.tile,elected Blank.via,and_self]

theorem tail : Unchanged (finish c e winner x j) := by
  unfold finish drain rearm
  dsimp only
  split <;> simp only [cons,append,Blank.wait,Blank.quad,Blank.arrive,elected Blank.arrive,
    Blank.meeting,Blank.endStep,nil,and_self]

theorem body : Unchanged (segment e winner c k fk x b pair h prev lo hi) := by
  have fence : Unchanged (acquireAt c x b prev) := by
    unfold acquireAt
    split <;> simp only [cons,Blank.fence,nil,and_self]
  simp only [segment,copies,beginKV,beginQ,keys,queries,values,append,cons,Blank.wait,
    elected Blank.arrive,elected Blank.tile,elected Blank.via,fence,loop,tail,and_self]

theorem scan : Unchanged (loader_scan (S.prog.env t) c (words c p.ℓ) (params t)) := by
  unfold loader_scan loads fetch requestCount
  dsimp only
  split <;> split <;> simp [rounds,append,cons,nil,Blank.load,Blank.sync,Blank.meeting,Blank.fence]

theorem head : Unchanged (Tile.start :: (arguments c t ++
    prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) 14 ++
      [exchange (S.prog.env t) 758 (fun _ => 0)])) := by
  simp only [arguments,prologue,cons,append,Blank.waitStart,Blank.load,Blank.twin,Blank.meeting,
    Blank.init,Blank.bar,Blank.wg,nil,and_self]

theorem choose : Unchanged (choices (S.prog.env t) c (params t) b) := by
  unfold choices prior
  split <;> simp only [cons,append,nil,Blank.load,Blank.meeting,and_self]

end Unchanged
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Unchanged.body
