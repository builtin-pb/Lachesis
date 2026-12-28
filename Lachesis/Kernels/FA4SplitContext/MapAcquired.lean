import Kernels.FA4SplitContext.MapVisible

/-! # The acquire at instruction 1177 separates the release from every V issue -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

open Strip
variable {xs ys : List (Entry Location)} {winner : Fin 32} {kl fk : KLaunch}
  {pc top : Nat} {env : Env Reg Location}

private def Ahead (xs : List (Entry Location)) :=
  ∀ y ∈ xs, y.pc < 1191 ∨ 1303 ≤ y.pc

private def Behind (xs : List (Entry Location)) :=
  ∀ y ∈ xs, y.pc ≠ 1013

private def Crosses (c : FA4SplitContext.Call) (x : Nat) (xs : List (Entry Location)) :=
  ∃ l r, xs = l ++ fenceAt 1177 (.tmapAcquire (c.base .maps + 128*x)) :: r ∧
    Ahead l ∧ Behind r

private theorem Crosses.prepend (a : Ahead ys) (cr : Crosses c x xs) : Crosses c x (ys ++ xs) := by
  obtain ⟨l,r,rfl,h,d⟩ := cr
  exact ⟨ys++l,r,(List.append_assoc ..).symm,List.forall_mem_append.mpr ⟨a,h⟩,d⟩

set_option maxHeartbeats 900000 in
private theorem ahead_work : Ahead (working c p f t b) := by
  have front : Ahead (loaderStart c p f t) := by
    unfold Ahead loaderStart prepareSlot
    split <;> simp [arguments,Prepare.read,twins,prologue,exchange,Prepare.offered,initFence,
      Prepare.barrier,adjust,copyMap,inPair,seed,Tile.start]
  have sc : Ahead (loader_scan (S.prog.env t) c (words c p.ℓ) (params t)) := by
    unfold Ahead loader_scan loads fetch requestCount
    dsimp only
    split <;> split <;> simp [rounds,exchange,Prepare.offered,Prepare.read,warpSync,fenceAt,Scan.pc]
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨front,sc⟩,?_⟩
  unfold Loader.choices prior
  split <;> simp [exchange,Prepare.offered,Prepare.read]

private theorem behind_loop :
    Behind (moreKeys c kl fk env winner x b h top n j i) := by
  induction n generalizing i j with
  | zero => simp [Behind,moreKeys]
  | succ n ih =>
    rw [moreKeys]
    refine List.forall_mem_append.mpr ⟨?_,ih⟩
    by_cases w : winner = env.lane <;>
      simp [issuePair,beginKV,keys,values,byWinner,w,observe,exchange,Prepare.offered,
        release,direct,indirect]

set_option maxHeartbeats 1200000 in
private theorem through (ne : b ≠ 4294967295) : Crosses c t.2.1.val (active c p f t b) := by
  refine Crosses.prepend ahead_work ?_
  unfold loadTile
  dsimp only
  rw [← List.cons_append]
  refine Crosses.prepend ?_ (Crosses.prepend ?_ ?_)
  · simp [Ahead,offsets,Prepare.read]
  · unfold Ahead changed
    rw [if_neg ne]
    unfold group
    split <;> simp [exchange,Prepare.offered,Loader.mark,warpSync,replacements,edit,fenceAt]
  simp only [segment,copies,List.append_assoc]
  generalize Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = win
  iterate 6
    refine Crosses.prepend ?_ ?_
    rotate_left
  all_goals first
    | solve
      | unfold Ahead
        by_cases w : win = (S.prog.env t).lane <;>
          simp [beginKV,beginQ,keys,queries,byWinner,w,observe,exchange,Prepare.offered,release,direct]
    | skip
  rw [acquireAt,if_neg ne,List.singleton_append]
  refine ⟨[],_,rfl,by simp [Ahead],?_⟩
  refine List.forall_mem_append.mpr ⟨?_,List.forall_mem_append.mpr
    ⟨?_,List.forall_mem_append.mpr ⟨behind_loop,?_⟩⟩⟩
  all_goals by_cases w : win = (S.prog.env t).lane <;>
    simp [beginKV,values,byWinner,w,observe,exchange,Prepare.offered,release,
      indirect,finish,drain,rearm,leave,read4]

theorem acquired {y : Entry Location} (bands : Bands c p f t b i j) (ne : b ≠ 4294967295)
    (hit : (active c p f t b)[q]? = some y) (low : 1191 ≤ y.pc) (high : y.pc < 1303) :
    Acquired c p f t b j q := by
  obtain ⟨l,r,eq,left,right⟩ := through (c:=c) (p:=p) (f:=f) (t:=t) ne
  have pub := bands.publish
  rw [eq] at hit pub
  refine ⟨l.length,?_,?_,by rw [eq,List.getElem?_append_right (le_refl _),Nat.sub_self];rfl⟩
  · by_contra! bad
    rw [List.getElem?_append_right bad] at pub
    cases a : j+11-l.length with
    | zero => rw [a,List.getElem?_cons_zero] at pub; cases pub
    | succ s =>
      rw [a,List.getElem?_cons_succ] at pub
      exact right _ (List.mem_of_getElem? pub) rfl
  rcases lt_trichotomy q l.length with h|rfl|h
  · rw [List.getElem?_append_left h] at hit
    exact ((left _ (List.mem_of_getElem? hit)).elim low.not_gt high.not_ge).elim
  · rw [List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero] at hit
    cases hit
    exact (show ¬1191 ≤ 1177 by decide) low |>.elim
  exact h

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.acquired
