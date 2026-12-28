import Kernels.FA4Backward.Main.ComputeValueReceipt
import Kernels.FA4Backward.Main.PulseSeries
import Kernels.FA4Backward.Main.LoadReadMulticast

/-! # The six paired commits to internal counters

A rank takes seat zero at its own word. Both signals arrive at
that phase by the same completion, with their actual rank names. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i c p : Nat} {o e : H.E} {u : Told} {v : Val}

theorem commit_past (h : Active D t) (dest : p ∈ [64,80,112,120,144,336]) :
    (mmaBook D t).pre.length+2 < sendAt D t p i 0 := by
  let B := mmaBook D t
  have start : B.baseAt 0 = B.pre.length := by simp [Book.baseAt,Book.page]
  have later (k : Nat) (hk : 0 < k) : B.pre.length+2 < B.baseAt k := by
    rw [← start]
    refine Book.apart B hk ?_
    change 2 < (Issuer.warm D t ++ [Issuer.waitAt t 320 0]).length
    exact (List.getElem?_eq_some_iff.mp
      (show (Issuer.warm D t ++ [Issuer.waitAt t 320 0])[2]? = some Issuer.after from rfl)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
  rcases dest with rfl|rfl|rfl|rfl|rfl|rfl
  · change B.pre.length+2 < B.baseAt i + send D t 64 i 0
    unfold Book.baseAt
    simp only [send]
    omega
  · change B.pre.length+2 < B.baseAt i + send D t 80 i 0
    unfold Book.baseAt
    simp only [send]
    split <;> omega
  · exact lt_of_lt_of_le (later _ h.tiles.1) (Nat.le_add_right _ _)
  · exact lt_of_lt_of_le (later _ h.tiles.1) (Nat.le_add_right _ _)
  · exact lt_of_lt_of_le (later (i+1) (Nat.succ_pos _)) (Nat.le_add_right _ _)
  exact lt_of_lt_of_le (later (i+1) (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem Ticket.committed (s : Ticket D t p c i 0)
    (dest : p ∈ [64,80,112,120,144,336]) (even : block t%2 = 0)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (hr : (H.runs t)[pos t (sendAt D t p i 0)]? = some (reported t p u))
    (own : H.X.ev o = .own t (t,pos t (sendAt D t p i 0)) 0 (.issue .commit))
    (ev : H.X.ev e = .unit o (.signal (sharedBytes c p 8) (.mb 1 0) v)) :
    Arr D H pos (.mb c p) i 0 e := by
  have effect : Effect H e t (pos t (sendAt D t p i 0)) (.mb c p) (.mb 1 0) :=
    .unit o .commit v own ev
  refine s.arrive emb own (.inr ⟨by rw [issueOf,ev],_,rfl⟩) ?_ effect.bytes ?_
  · have exchange : p ≠ 344 := by simp at dest; omega
    rw [stamp,ite_eq_right exchange,ite_eq_left dest]
    exact Stamp.multicast even hr own ev
  have upd : (Word.internal p).upd 0 = .mb 1 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
    rcases dest with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [upd]
  exact effect.update

theorem commit_receipt (s : ∀ r < 2, Ticket D t p (block t+r) i 0)
    (dest : p ∈ [64,80,112,120,144,336]) (even : block t%2 = 0)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (hr : (H.runs t)[pos t (sendAt D t p i 0)]? = some (reported t p u))
    (place : AtIssue H t (pos t (sendAt D t p i 0)) e) (obj : H.X.obj e ∨ H.X.blocks e) :
    ∃ c, Receipt D H pos t (sendAt D t p i 0) e c p (Arr D H pos) (Wait D H pos) := by
  have first := s 0 (by decide)
  have hw : warp t = 12 := by
    rw [first.warpEq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
    rcases dest with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine Receipt.multicast first.active hw even emb (commit_past first.active dest) hr place obj ?_
  intro r rank o v own ev
  exact ⟨i,0,(s r rank).committed dest even emb hr own ev⟩

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.commit_receipt
