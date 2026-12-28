import Kernels.FA4SplitContext.MatrixProgressCreditBlank

/-! # The loader sees all four correction releases before returning the credit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {winner : Fin 32} {k fk : KLaunch}
  {pc x r h n top i j b prev tx : Nat} {ls : List Location}
  {es xs : List (Entry Location)} {y : Entry Location}

namespace Clears

theorem scan : Clears (loader_scan (S.prog.env t) c (words c p.ℓ) (params t)) := by
  unfold loader_scan loads fetch requestCount
  dsimp only
  split <;> split <;> simp [Tile.rounds]

set_option maxHeartbeats 1100000 in
theorem head : Clears (Loader.working c p f t b) := by
  unfold Loader.working Loader.opening
  rw [append,append]
  refine ⟨⟨?_,scan⟩,?_⟩
  · unfold loaderStart prepareSlot
    split <;> simp [arguments,prologue,copyMap,inPair]
  unfold Loader.choices Loader.prior
  split <;> simp

theorem change : Clears (changed e winner ls c k b prev) := by
  unfold changed Loader.group
  split_ifs <;> simp [replacements]

@[simp] theorem selected (ok : Blank y) : Clears (byWinner e winner pc y) := by
  unfold byWinner
  split <;> simp [ok]

@[simp] theorem startKV : Clears (beginKV e (shared x) winner pc j tx) := by
  simp only [beginKV,cons,Blank.wait,true_and]
  exact selected (Blank.arrive (by unfold fullOff;omega))

@[simp] theorem pairClear : Clears (issuePair c k fk e winner x b h j r) := by
  simp [issuePair,Loader.keys,Loader.values]

@[simp] theorem loop : Clears (moreKeys c k fk e winner x b h top n j r) := by
  induction n generalizing j r with
  | zero => simp [moreKeys]
  | succ n ih => simp [moreKeys,ih]

theorem copiesClear {pair lo hi} : Clears (Loader.copies e winner c k fk x b pair h prev lo hi) := by
  have aq : Clears (acquireAt (L:=Location) c x b prev) := by unfold acquireAt;split <;> simp
  simp [Loader.copies,Loader.keys,Loader.queries,Loader.values,beginQ,aq,
    Blank.arrive (t:=x) (j:=0) (by decide),Blank.arrive (t:=x) (j:=8) (by decide)]

end Clears

theorem before_loader :
    ∃ xs winner j, Clears xs ∧ Loader.active c p f t b =
      xs ++ Loader.finish c (S.prog.env t) winner t.2.1.val j := by
  simp only [Loader.active,Loader.loadTile,Loader.segment]
  rw [← List.singleton_append]
  simp only [←List.append_assoc]
  refine ⟨_,_,_,?_,rfl⟩
  simp [Clears.head,Loader.offsets,Clears.change,Clears.copiesClear]

theorem loader_only {i m : Nat} {r : Record}
    (get : (Loader.active c p f t b)[i]?=some y)
    (shape : y.shape m r) (hit : Wanted r) :
    ∃ j < i, (Loader.active c p f t b)[j]?=some (observe 1308 (shared t.2.1.val 256 8) false) := by
  obtain ⟨xs,winner,d,pre,eq⟩ := before_loader (c:=c) (p:=p) (f:=f) (t:=t) (b:=b)
  rw [eq] at get ⊢
  suffices xs.length+3 < i by
    refine ⟨_,this,?_⟩
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  by_contra! no
  by_cases lt : i<xs.length
  · rw [List.getElem?_append_left lt] at get
    exact (pre _ (List.mem_of_getElem? get) shape).1 hit
  rw [List.getElem?_append_right (by omega)] at get
  have le : i-xs.length ≤ 3 := by omega
  generalize i-xs.length=j at le get
  interval_cases j <;> simp [Loader.finish] at get <;> subst y
  · exact (Blank.wait shape).1 hit
  · exact (Blank.quad shape).1 hit
  · exact (Blank.arrive (by decide) shape).1 hit
  exact (Blank.wait shape).1 hit

end Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
