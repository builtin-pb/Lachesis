import Kernels.FA4SplitContext.CopyPacket

/-! # There is just one mailbox receive in the loader walk -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Strip
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    {x m i b n h j pc top : Nat} {e : Env Reg Location}
    {k fk : KLaunch} {winner : Fin 32}

def Before (es : List (Entry Location)) := ∀ y ∈ es, y.pc ≠ 1304

private theorem before_work : Before (working c p f t b) := by
  have front : Before (loaderStart c p f t) := by
    unfold Before loaderStart prepareSlot
    split <;> simp [arguments,Prepare.read,twins,prologue,exchange,Prepare.offered,initFence,
      Prepare.barrier,adjust,copyMap,inPair,seed,Tile.start]
  have sc : Before (loader_scan (S.prog.env t) c (words c p.ℓ) (params t)) := by
    unfold Before loader_scan loads fetch requestCount
    dsimp only
    split <;> split <;> simp [rounds,exchange,Prepare.offered,Prepare.read,warpSync,fenceAt,Scan.pc]
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨front,sc⟩,?_⟩
  unfold Loader.choices prior
  split <;> simp [exchange,Prepare.offered,Prepare.read]

theorem before_loop : Before (moreKeys c k fk e winner x b h top n j i) := by
  induction n generalizing i j with
  | zero => simp [Before,moreKeys]
  | succ n ih =>
    rw [moreKeys]
    refine List.forall_mem_append.mpr ⟨?_,ih⟩
    by_cases w : winner = e.lane <;>
      simp [issuePair,beginKV,keys,values,byWinner,w,observe,exchange,Prepare.offered,
        release,direct,indirect]

theorem Received.prepend {es xs : List (Entry Location)}
    (first : Before es) (second : Received x xs) : Received x (es ++ xs) := by
  intro l y at_ pc
  by_cases small : l < es.length
  · rw [List.getElem?_append_left small] at at_
    exact (first y (List.mem_of_getElem? at_) pc).elim
  rw [List.getElem?_append_right (by omega)] at at_
  obtain ⟨i,lt,h⟩ := second _ _ at_ pc
  refine ⟨es.length+i,by omega,?_⟩
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact h

theorem received_last :
    Received x (finish c e winner x j) := by
  intro idx y at_ pc
  cases idx with
  | zero =>
    obtain rfl := Option.some.inj at_
    exact (show 1303 ≠ 1304 by decide) pc |>.elim
  | succ i => exact ⟨0,by omega,rfl⟩

set_option maxHeartbeats 1300000 in
theorem received_segment {prev pair lo hi : Nat} :
    Received x (segment e winner c k fk x b pair h prev lo hi) := by
  simp only [segment,copies,List.append_assoc]
  iterate 10
    refine Received.prepend ?_ ?_
    rotate_left
  all_goals first
    | exact before_loop
    | exact received_last
    | (unfold Before acquireAt; split <;> simp [fenceAt])
    | unfold Before; by_cases w : winner = e.lane <;>
        simp [beginKV,beginQ,keys,values,queries,byWinner,w,observe,exchange,Prepare.offered,
          release,direct,indirect]

theorem received : Received t.2.1.val (active c p f t b) := by
  refine Received.prepend before_work ?_
  unfold loadTile
  dsimp only
  rw [← List.cons_append]
  refine Received.prepend ?_ (Received.prepend ?_ received_segment)
  · simp [Before,offsets,Prepare.read]
  unfold Before changed
  split
  · simp
  unfold group
  split <;> simp [exchange,Prepare.offered,Loader.mark,warpSync,replacements,edit,fenceAt]

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.received
