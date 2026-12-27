import Kernels.SparseAttention.OutputBarrier
import Kernels.SparseAttention.GatherRegs

/-! # Two elected senders issue the two distinct TMA strips per batch -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Output Box

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
  {r i s j n m a : Nat} {live : Bool}

namespace Output

def sentPC : Nat → Nat | 0 => 1554 | 1 => 1745 | 2 => 1936 | _ => 2128
def sendCost (j : Nat) := sentPC j - sendPC j

theorem source0 : source t s = adr (Head.out.start s (strip (wp t) 0)) := by
  unfold source adr Head.start strip; omega

theorem source_j (hw : wp t < 2) (hs : s < 3) (hj : j < 4) :
    AluOp.apply (.add 32) [source t s,delta j] = adr (Head.out.start s (strip (wp t) j)) := by
  rw [a_add]; unfold source adr Head.start strip delta; omega

theorem send0 (hw : wp t < 2) :
    AluOp.apply (.shl 32) [wp t,7] = 64 * strip (wp t) 0 := by
  rw [a_shl (P := 128) rfl]; unfold strip; omega

theorem send1 (hw : wp t < 2) :
    AluOp.apply (.or 32) [64 * strip (wp t) 0,64] = 64 * strip (wp t) 1 := by
  rcases (by omega : wp t = 0 ∨ wp t = 1) with h|h <;> rw [h] <;> rfl

theorem send2 (hw : wp t < 2) :
    AluOp.apply (.add 32) [64 * strip (wp t) 0,256] = 64 * strip (wp t) 2 := by
  rw [a_add]; unfold strip; omega

theorem send3 (hw : wp t < 2) :
    AluOp.apply (.add 32) [64 * strip (wp t) 0,320] = 64 * strip (wp t) 3 := by
  rw [a_add]; unfold strip; omega

theorem send_bound (hw : wp t < 2) (hs : s < 3) (hj : j < 4) :
    adr (Head.out.start s (strip (wp t) j)) < 2^32 := by unfold adr Head.start strip; omega

end Output

namespace Walk
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option pp.maxSteps 150

private theorem untest (hj : j < 4) (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n (sentPC j) m (resume t r i j live a ++ b) q) :
    Walk (env k d t) n (sentPC j) m (offer t r i j live a ++ b) q := by
  have ht : 1557 ≤ testReg j := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl <;> decide
  have miss : (resume t r i j live a).lookup (testReg j) = none := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl <;>
      cases live <;> rfl
  intro st hs
  refine cont st ⟨hs.pc,hs.mt,?_,trivial⟩
  intro x v hx
  apply hs.kn
  have ne : x ≠ testReg j := by
    intro he; subst x
    rw [List.lookup_append,miss,Option.none_or] at hx
    exact Nat.not_lt_of_le ht (low _ _ hx)
  rw [offer,List.cons_append,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
  exact hx

local macro "sendCoords " ht:ident t:ident send:ident hs:ident i:ident live:ident j:num : tactic => do
  let shift ← `(tactic| refine Go.alu $ht (ns := [wp $t,7]) rfl rfl
    (by cases $live:ident <;> rfl) rfl rfl (send0 $send) ?_)
  if j.getNat == 0 then return shift
  let coord ← if j.getNat == 1 then `(send1 $send)
    else if j.getNat == 2 then `(send2 $send) else `(send3 $send)
  `(tactic| (
    refine Go.alu $ht (ns := [source $t ($i%3),delta $j]) rfl rfl
      (by cases $live:ident <;> rfl) rfl rfl (source_j (j := $j) $send $hs (by decide)) ?_
    $shift:tactic
    refine Go.alu $ht rfl rfl rfl rfl rfl $coord ?_))

local macro "sendChosen " h:ident ht:ident t:ident send:ident hs:ident hr:ident
    i:ident live:ident rest:ident room:ident j:num cut:num : tactic =>
  `(tactic| (
    refine Go.past $ht rfl rfl rfl (ind_zero (by omega)) ?_
    iterate 3 refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
    refine elect $h rfl rfl rfl rfl ?_
    by_cases win : elected $t
    · simp only [ite_eq_left win]
      refine Go.aluYes $ht rfl rfl rfl rfl rfl rfl rfl
        (show (if elected $t then 1 else 0) ≠ 0 by rw [ite_eq_left win]; decide) ?_
      iterate 2 refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
      refine Go.past $ht rfl rfl rfl rfl ?_
      sendCoords $ht $t $send $hs $i $live $j
      refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
      refine oStore $h rfl rfl $hr $hs (strip_lt (j := $j) $send (by decide))
        (by cases $live:ident <;> rfl) ?_ rfl rfl (by cases $live:ident <;> rfl) ?_
      · refine Gather.disp ?_ (send_bound $send $hs (by decide))
        first | rfl | rw [← source0]; cases $live:ident <;> rfl
      exact oDrop $cut $rest $room rfl rfl
    · simp only [ite_eq_right win]
      refine Go.aluNo $ht rfl rfl rfl (show (if elected $t then 1 else 0) = 0 from ite_eq_right win) ?_
      iterate 2 refine Go.alu $ht rfl rfl rfl rfl rfl rfl ?_
      refine Go.taken $ht rfl rfl rfl (show 1 ≠ 0 by decide) ?_
      exact Go.mono (oDrop 7 $rest $room rfl rfl) (by omega)))

theorem oSend (h : Setup k d) (hr : r < rows k) (hj : j < 4)
    (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n (sentPC j) (m + if wp t < 2 then 1 else 0)
      (resume t r i j live a ++ b) q) :
    Walk (env k d t) (n+sendCost j) (sendPC j) m (offer t r i j live a ++ b)
      (Tree.oSend t r (i%3) j q) := by
  have ht := h.ofText t
  have hs : i%3 < 3 := Nat.mod_lt _ (by decide)
  have rest := untest hj low cont
  by_cases send : wp t < 2
  · rw [Tree.oSend,ite_eq_left send]
    rw [ite_eq_left send] at rest
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl
    · have room := upper (z := offer t r i 0 live a) (bound := 1916) low (by decide)
        (by cases live <;> rfl)
      sendChosen h ht t send hs hr i live rest room 0 10
    · have room := upper (z := offer t r i 1 live a) (bound := 2120) low (by decide)
        (by cases live <;> rfl)
      sendChosen h ht t send hs hr i live rest room 1 12
    · have room := upper (z := offer t r i 2 live a) (bound := 2326) low (by decide)
        (by cases live <;> rfl)
      sendChosen h ht t send hs hr i live rest room 2 12
    · have room := upper (z := offer t r i 3 live a) (bound := 2468) low (by decide) rfl
      sendChosen h ht t send hs hr i live rest room 3 12
  · rw [Tree.oSend,ite_eq_right send]
    rw [ite_eq_right send] at rest
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl <;>
      refine Go.taken ht rfl rfl rfl (ind_ne.mpr (by omega)) (Go.mono rest ?_) <;>
        omega

end Walk
end Lachesis.SparseAttention
