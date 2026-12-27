import Kernels.SparseAttention.BankBoxes
import Kernels.SparseAttention.BankExchange
import Kernels.SparseAttention.OutputPlan

/-! # Output staging and asynchronous transfers -/

namespace Lachesis.SparseAttention.Bank.Checks
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {r i j v a s : Nat} {f : Nat → Nat} {live : Bool}

private theorem chunk {next : Told → Pick → Tree}
    (hw : wp t < 4) (hs : s < 3) (hj : j < 4) (hv : v < 8)
    (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask (Output.chunk t.1 (Output.dest s t.2 j v) a f) next) := by
  refine bare rfl ?_ more
  rintro m u v' _ ⟨y,_,rfl⟩
  refine .idle ⟨?_,by simp⟩
  intro st h a ha l hl
  obtain rfl := List.mem_singleton.mp h
  cases List.mem_singleton.mp ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hx
  unfold wp at hw
  have atByte := Output.byte_at (s := s) (x := x/2) (y := x%2)
    (show t.2.val < 128 by omega) hj hv (by omega) (by omega)
  rw [Nat.div_add_mod] at atByte
  rw [atByte]
  have := Output.strip_lt (b := t.2.val/64) (by omega) hj
  apply Safe.weaken
  exact Safe.kv hs (by omega) (by omega) (by omega)

private theorem write (hw : wp t < 4) (hs : s < 3) (hj : j < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.oWrite t s j a f q) :=
  batch (fun _ hv _ cont => chunk hw hs hj hv fun _ _ => cont) more

private theorem send (hs : s < 3) (hj : j < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.oSend t r s j q) := by
  unfold Tree.oSend
  split
  · rename_i hw
    refine elect ?_
    split
    · refine record ?_ more
      intro u
      refine .idle ⟨by simp [Stages,storeRec],?_⟩
      intro st h a ha l hl
      obtain rfl := List.mem_singleton.mp h
      rcases List.mem_cons.mp ha with he|he
      · subst a
        exact (Clean.bank (a := .out) hs (Output.strip_lt hw hj) _ hl).weaken
      · obtain rfl := List.mem_singleton.mp he
        exact (Clean.host _ hl).weaken
    · exact more
  · exact more

private theorem syncOut (more : Checks boot runs t q) : Checks boot runs t (Tree.oBarrier t j q) := by
  refine fence ?_
  split
  · exact fence (bar more)
  · exact bar more

private theorem outBatch (hw : wp t < 4) (hs : s < 3) (hj : j < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.oBatch t r s j live a q) := by
  unfold Tree.oBatch
  split
  · exact tcRead Clean.cells fun _ _ => tcWait (write hw hs hj (syncOut (send hs hj more)))
  · exact write hw hs hj (syncOut (send hs hj more))

theorem output (hw : wp t < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.output t r i live a q) := by
  refine wait (by unfold Word; omega) (fence (fence (batch ?_ (record ?_ more))))
  · exact fun _ hj _ cont => outBatch hw (by omega) hj cont
  · exact fun _ => .idle ⟨by simp [Stages],by simp⟩

end Lachesis.SparseAttention.Bank.Checks
#print axioms Lachesis.SparseAttention.Bank.Checks.output
