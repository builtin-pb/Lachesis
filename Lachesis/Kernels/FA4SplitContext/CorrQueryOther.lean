import Kernels.FA4SplitContext.CorrQueryPlain

/-! # The loader prefix and the repeated K/V transfers -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {winner : Fin 32} {k fk : KLaunch}
  {pc x r h n top i j b prev tx : Nat} {ls : List Location}
  {es xs : List (Entry Location)} {y : Entry Location}

def Clears (es : List (Entry Location)) := ∀ y ∈ es, Plain y

namespace Clears

@[simp] theorem nil : Clears [] := by simp [Clears]
@[simp] theorem cons : Clears (y::xs) ↔ Plain y ∧ Clears xs := by simp [Clears]
@[simp] theorem append : Clears (es++xs) ↔ Clears es ∧ Clears xs := List.forall_mem_append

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

theorem chosen (yes : Plain y) : Clears (byWinner e winner pc y) := by
  unfold byWinner
  split <;> simp [yes]

end Clears

def Elsewhere (c : FA4SplitContext.Call) (k fk : KLaunch) (x b : Nat) (y : Entry Location) :=
    ((∃ pc j d r h, y = direct pc c k x .k c.keys (64*d) r h (slice j d) (fullOff j)) ∨
     ∃ pc j d r h, 1191≤pc ∧ pc<1303 ∧
       y = indirect pc c k fk x (c.k (b+1)) (64*d) r h (slice j d) (fullOff j))
def Other (c : FA4SplitContext.Call) (k fk : KLaunch) (x b : Nat) (e : Env Reg Location)
    (winner : Fin 32) (es : List (Entry Location)) : Prop :=
  ∀ y ∈ es, Plain y ∨ winner=e.lane ∧
    Elsewhere c k fk x b y


namespace Other

theorem plain (yes : Clears es) : Other c k fk x b e winner es := fun _ mem => .inl (yes _ mem)

theorem append : Other c k fk x b e winner (es++xs) ↔
    Other c k fk x b e winner es ∧ Other c k fk x b e winner xs := List.forall_mem_append

private theorem key_one {q d} : Other c k fk x b e winner
    (byWinner e winner q (direct pc c k x .k c.keys (64*d) r h (slice j d) (fullOff j))) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact .inl Plain.meeting
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨by assumption,.inl ⟨pc,j,d,r,h,rfl⟩⟩
  contradiction

theorem key : Other c k fk x b e winner (Loader.keys e winner c k x pc j r h) := by
  simp only [Loader.keys,append,key_one,and_self]

private theorem value_one {q d} (lo : 1191≤pc) (hi : pc<1303) : Other c k fk x b e winner
    (byWinner e winner q
      (indirect pc c k fk x (c.k (b+1)) (64*d) r h (slice j d) (fullOff j))) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact .inl Plain.meeting
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨by assumption,.inr ⟨pc,j,d,r,h,lo,hi,rfl⟩⟩
  contradiction

theorem value (lo : 1191≤pc) (hi : pc+13<1303) :
    Other c k fk x b e winner (Loader.values e winner c k x pc fk b j r h) := by
  unfold Loader.values
  exact append.mpr ⟨value_one (by omega) (by omega),value_one (by omega) (by omega)⟩

theorem begin_ : Other c k fk x b e winner (beginKV e (shared x) winner pc j tx) := by
  apply plain
  simp only [beginKV,Clears.cons,Plain.wait,true_and]
  exact Clears.chosen (Plain.arrive (by unfold fullOff; omega))

theorem loop : Other c k fk x b e winner (moreKeys c k fk e winner x b h top n j i) := by
  induction n generalizing j i with
  | zero => exact plain Clears.nil
  | succ n ih =>
    simp only [moreKeys,issuePair,append,begin_,key,value (by decide : 1191≤1281) (by decide),ih,and_self]

end Other
end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.Other.loop
