import Kernels.FA4Causal.RulesSeg
import Kernels.FA4Causal.RulesOwn
import Kernels.FA4Causal.RulesMeet
import Kernels.FA4Causal.RulesCopy
import Kernels.FA4Causal.RulesMma

/-! # The walk through the text: what each part starts with -/

namespace Lachesis.FA4Causal
open Front Flow

/-- The registers that the first lines fill, and that hold their numbers to the end: the thread's and the block's place, the sizes, the log-sum-exp's address and strides, the places of the four maps, the four dividers (two shifts, a multiplier, the divisor: heads, a group's heads, its tiles, the last group's heads), the shared array, the thread and its warp, the barriers and the answer's place. -/
def base (k : KLaunch) (q : Call) (t : Thread k) : Regs :=
  [(0, t.2.val), (1, t.1.val % q.blocks), (2, t.1.val / q.blocks % q.heads), (3, t.1.val / (q.blocks * q.heads)),
   (4, q.queries), (5, q.keys), (6, q.queries * q.heads), (7, q.queries), (8, q.lse), (9, 1572864), (10, 1835008), (11, 2097152), (12, 2359296),
   (13, (k.arg 18).field 8 1), (14, (k.arg 18).field 9 1), (15, (k.arg 18).field 4 4), (16, q.heads),
   (17, (k.arg 20).field 8 1), (18, (k.arg 20).field 9 1), (19, (k.arg 20).field 4 4), (20, q.group),
   (21, (k.arg 22).field 8 1), (22, (k.arg 22).field 9 1), (23, (k.arg 22).field 4 4), (24, q.group * q.blocks),
   (25, (k.arg 24).field 8 1), (26, (k.arg 24).field 9 1), (27, (k.arg 24).field 4 4), (28, max (q.pairs % q.group) 1),
   (30, adr 0), (32, t.2.val), (36, wp t), (59, adr 16), (68, adr 80), (77, adr 112), (78, adr 96), (87, adr 144), (104, adr 208), (105, adr 192), (114, adr 224), (119, adr 2336),
   (121, t.1.val % q.blocks), (122, t.1.val / q.blocks % q.heads), (123, t.1.val / (q.blocks * q.heads)), (129, adr 2344), (134, ln t), (136, adr 2352)]

/-- Where a warp's own part begins. -/
def entry (w : Nat) : Nat := if 13 < w then 318 else if w = 12 then 742 else if w = 13 then 186 else 1378

/-- Steps enough for any part. -/
def enough (q : Call) : Nat := 6000 * ((q.nblocks + 1) * ((q.keys + 127) / 128 + 3))

theorem mets_append (F G : List Entry) : mets (F ++ G) = mets F + mets G := by unfold mets; rw [List.filter_append, List.length_append]

theorem World.n_le {k : KLaunch} {q : Call} {c : Nat} {W : World} (t : Nat) : W.n k q c t ≤ (q.keys + 127) / 128 + 1 := by
  unfold World.n Call.visits_ Call.reach; omega
theorem World.n_pos {k : KLaunch} {q : Call} {c : Nat} {W : World} (t : Nat) : 0 < W.n k q c t := by
  unfold World.n Call.visits_; omega
theorem World.Lawful.block {k : KLaunch} {q : Call} {c c' : Nat} {W : World} (h : W.Lawful k q c') (hc : c < q.nblocks) {t : Nat} (ht : t < W.T) : W.block k c t < q.nblocks := by
  cases t with
  | zero => exact hc
  | succ t => obtain ⟨c', h', e⟩ := h.yes t ht; change ((clcAnswer k.clusters (W.resp t)).bind id).getD 0 < _; rw [e]; exact h'

end Lachesis.FA4Causal
