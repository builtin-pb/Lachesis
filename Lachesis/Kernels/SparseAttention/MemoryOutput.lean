import Kernels.SparseAttention.MemoryLane

/-! # Four output batches after the final PV wait -/

namespace Lachesis.SparseAttention.Memory.Checks
open Front

variable {k : KLaunch} {t : Thread k} {P : Sites} {s : Cursor} {q : Tree}
    {r i j I a b : Nat} {live : Bool} {xs : Nat → Nat}

private theorem send (ha : a < 4) (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : Checks P (outPos t (I+tiles k r-1) live (a+1)) q) :
    Checks P (chunks t (I+tiles k r-1) live a 8)
      (Tree.oSend t r ((I+tiles k r-1)%3) a q) := by
  have absent (ne : ¬(wp t < 2 ∧ elected t)) :
      Checks P (chunks t (I+tiles k r-1) live a 8) q := by
    have eq : chunks t (I+tiles k r-1) live a 8 = outPos t (I+tiles k r-1) live (a+1) := by
      have eq : (a+1)*(live.toNat+Output.sends t) = a*(live.toNat+Output.sends t)+live.toNat := by
        rw [Nat.succ_mul,show Output.sends t = 0 from ite_eq_right ne]; omega
      unfold chunks outPos
      rw [eq]; rfl
    rwa [eq]
  unfold Tree.oSend
  split
  · rename_i hw
    refine elect ?_
    split
    · rename_i chosen
      refine emit rfl (fun _ ev => vis _ _ (.send ha hw chosen live ev)) ?_ (fun _ _ => more)
      rintro _ _ _ _ rfl
      change (chunks t (I+tiles k r-1) live a 8).issue = _
      have eq : (a+1)*(live.toNat+Output.sends t) = a*(live.toNat+Output.sends t)+live.toNat+1 := by
        rw [Nat.succ_mul,show Output.sends t = 1 from ite_eq_left ⟨hw,chosen⟩]; omega
      unfold Cursor.issue chunks outPos
      rw [eq]; rfl
    · rename_i ne
      exact absent fun e => ne e.2
  · rename_i ne
    exact absent fun e => ne e.1

private theorem barrier (more : Checks P s q) :
    Checks P s (Tree.oBarrier t a q) := by
  refine fence ?_
  split
  · exact fence (bar more)
  · exact bar more

private theorem write (ha : a < 4) (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : Checks P (chunks t (I+tiles k r-1) live a 8) q) :
    Checks P (chunks t (I+tiles k r-1) live a 0) (Tree.oWrite t ((I+tiles k r-1)%3) a b xs q) := by
  refine batch (pos := chunks t (I+tiles k r-1) live a) ?_ more
  intro v hv _ rest
  refine emit rfl (fun _ ev => vis _ _ (.finalOut ha hv live b (fun z => xs (8*v+z)) ev)) ?_
    (fun _ _ => rest)
  rintro _ _ _ _ ⟨_,_,rfl⟩
  rfl

set_option maxHeartbeats 1200000 in
private theorem outBatch (ha : a < 4) (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : Checks P (outPos t (I+tiles k r-1) live (a+1)) q) :
    Checks P (outPos t (I+tiles k r-1) live a)
      (Tree.oBatch t r ((I+tiles k r-1)%3) a live b q) := by
  have tail := barrier (t := t) (a := a) (send ha vis more)
  cases live with
  | false =>
    simp only [Tree.oBatch,Bool.false_eq_true,↓reduceIte]
    have eq : outPos t (I+tiles k r-1) false a = chunks t (I+tiles k r-1) false a 0 := rfl
    rw [eq]
    exact write ha vis tail
  | true =>
    simp only [Tree.oBatch,↓reduceIte]
    refine tcRead (fun _ e => vis _ _ (.finalIn ha e)) fun _ _ => tcWait ?_
    have eq : (outPos t (I+tiles k r-1) true a).issue = chunks t (I+tiles k r-1) true a 0 := rfl
    rw [eq]
    exact write ha vis tail

theorem output (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : ∀ s, Checks P s q) :
    Checks P s (Tree.output t r (I+tiles k r-1) live b q) := by
  refine wait (by omega) (fence (fence ?_))
  have zero : {Cursor.reset (pvMark (I+tiles k r-1)) with seen := true} = outPos t (I+tiles k r-1) live 0 := by
    simp [Cursor.reset,outPos]
  change Checks P ({Cursor.reset (pvMark (I+tiles k r-1)) with seen := true}) _
  rw [zero]
  refine batch (pos := outPos t (I+tiles k r-1) live)
    (fun _ ha _ rest => outBatch ha vis rest) (same rfl ?_ (fun _ _ => more _))
  rintro _ _ _ _ rfl
  exact ⟨⟨by simp [Stages],by simp,by simp⟩,rfl⟩

end Lachesis.SparseAttention.Memory.Checks
#print axioms Lachesis.SparseAttention.Memory.Checks.output
