import Kernels.FA4Causal.Num8
import Kernels.FA4Causal.Told8H

/-! # Warps 8 to 11 with their numbers: the log-sum-exp, the end of a tile, and of all

A script wrote the steps, the control as in `Walk8a` to `Walk8d`.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem lse8a {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {i L S0 M0 S1 M1 : Nat} (hL : L < q.nblocks) {n m : Nat} {F : List Entry}
    (cont : ∀ (f701 : Nat → Nat), ∀ m, (LogW (sc k) (S0 % 2 ^ 32) (M0 % 2 ^ 32) (f701 6533)) →
      Go po k d q t n 5769 m (([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t) ++ fr [6533] f701) F) :
    Go po k d q t (n + 21) 5748 m (([(6517, rowOf (wp t) (ln t)), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L]), (5578, S0), (5579, M0), (5582, (if nonzero (S0 % 2 ^ 32) then 1 else 0)), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t))
      (F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1) % 2) (flip_ _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1 + 1) % 2) (flip_ _) ?_
  refine Go.seg h 19 [4649, 4754, 6517, 4649, 4752, 4754, 4688, 4690, 4755, 5578, 5579, 5582, 6049, 6050, 6052, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [6528, 6533, 6535, 6539] rfl (by decide +kernel) ?_
  intro f701 A701 K701
  have k6528 : f701 6528 = q.row0 L := row0_ h hL rfl rfl (A701 5756 rfl) (A701 5757 rfl)
  have k6535 : f701 6535 = ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries) := out_ h hR k6528 (A701 5763 rfl) rfl (A701 5764 rfl)
  have k6539 : f701 6539 = lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64 := lse_ h hR (tileB_small h hL) (A701 5750 rfl) (A701 5751 rfl) (A701 5752 rfl) (A701 5753 rfl) (A701 5754 rfl) (A701 5755 rfl) k6528 (A701 5765 rfl) (A701 5766 rfl) (A701 5767 rfl) (A701 5768 rfl)
  have hL0 : LogW (sc k) (S0 % 2 ^ 32) (M0 % 2 ^ 32) (f701 6533) := log_ (sc_lt k) ((A701 5758 rfl).gives rfl) (A701 5759 rfl) ((A701 5760 rfl).gives rfl) ((A701 5761 rfl).gives rfl) ((A701 5762 rfl).gives rfl) rfl
  refine Go.keep (b' := ([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t) ++ fr [6533] f701) (Keeps.app (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))]) ⟨congrArg some k6539, congrArg some k6535, congrArg some k6528, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (Keeps.part 0 [6528, 6533, 6535, 6539] [6533] [] rfl rfl (by decide +kernel))) ?_
  refine Go.keep (b' := ([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t) ++ fr [6533] f701) (Keeps.app (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (Keeps.part 70 [6533] [6533] [6539, 6535, 6528, 4649, 4754, 4752, 6049, 6050, 6052, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] rfl rfl (by decide +kernel))) ?_
  refine Go.keep (b' := ([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t) ++ fr [6533] f701) (Keeps.app (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (Keeps.part 70 [6533] [6533] [6539, 6535, 6528, 4649, 4754, 4752, 6049, 6050, 6052, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] rfl rfl (by decide +kernel))) ?_
  exact cont _ _ hL0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem lse8b {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {i L S1 M1 : Nat} {n m : Nat} {F : List Entry}
    (cont : ∀ (f721 : Nat → Nat), ∀ m, (LogW (sc k) (S1 % 2 ^ 32) (M1 % 2 ^ 32) (f721 6545)) →
      Go po k d q t n 5780 m (([(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t) ++ fr [6545] f721) F) :
    Go po k d q t (n + 9) 5771 m (([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2), (6049, S1), (6050, M1), (6052, (if nonzero (S1 % 2 ^ 32) then 1 else 0))] ++ heldV8 k q t))
      (F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Go.seg h 9 [6539, 6528, 4649, 4754, 4752, 6049, 6050, 6052, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [6545, 6548] rfl (by decide +kernel) ?_
  intro f721 A721 K721
  have k6540 : f721 6540 = rowOf (wp t) (ln t) := cvt_row' hR (A721 5771 rfl)
  have k6548 : f721 6548 = ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) := out2_ h hR rfl (A721 5777 rfl) (A721 5778 rfl) k6540 (A721 5779 rfl)
  have hL1 : LogW (sc k) (S1 % 2 ^ 32) (M1 % 2 ^ 32) (f721 6545) := log_ (sc_lt k) ((A721 5772 rfl).gives rfl) (A721 5773 rfl) ((A721 5774 rfl).gives rfl) ((A721 5775 rfl).gives rfl) ((A721 5776 rfl).gives rfl) rfl
  refine Go.keep (b' := ([(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t) ++ fr [6545] f721) (Keeps.app (Keeps.app (a := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨congrArg some k6548, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (Keeps.part 0 [6545, 6548] [6545] [] rfl rfl (by decide +kernel))) ?_
  refine Go.keep (b' := ([(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t) ++ fr [6545] f721) (Keeps.app (Keeps.app (a := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (Keeps.part 66 [6545] [6545] [6548, 6539, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] rfl rfl (by decide +kernel))) ?_
  refine Go.keep (b' := ([(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t) ++ fr [6545] f721) (Keeps.app (Keeps.app (a := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) (Keeps.part 66 [6545] [6545] [6548, 6539, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] rfl rfl (by decide +kernel))) ?_
  exact cont _ _ hL1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem end8 {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {i N : Nat} (hi : i < W.T) {n m : Nat} {F : List Entry}
    (cont : ∀ m, Go po k d q t n 5835 m (([(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)] ++ heldV8 k q t)) F) :
    Go po k d q t (n + 53) 5782 m (([(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t))
      (⟨i + 1, N, 102, .wait answered (odd (i + 1))⟩ ::
        ⟨i + 1, N, 103, .told (W.resp i)⟩ ::
        ⟨i + 1, N, 104, .fence (.proxy (.sp .shared))⟩ ::
        ⟨i + 1, N, 105, .arrive noted 0⟩ ::
        F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Go.wait h rfl rfl (opd_adr (o := answered) (n := 0) rfl rfl (by unfold answered; omega)) rfl rfl (by unfold answered smBytes; omega) rfl (par_odd (m := i + 1) (by omega)) ?_
  refine Go.answer h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (opd_adr (o := answerAt) (n := 0) rfl rfl (by decide)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.seg h 33 [6563, 6563, 6562, 6561, 6560, 6560, 6559, 6558, 6557, 6557, 6556, 6555, 6554, 6553, 6552, 6551, 6550, 6549, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4678, 4688, 4690, 6593] rfl (by decide +kernel) ?_
  intro f961 A961 K961
  obtain ⟨hn, hL⟩ : f961 6565 = W.block k t.1 (i + 1) ∧ W.block k t.1 (i + 1) < q.nblocks := crd_block (c := t.1) h hW hi (A961 5800 rfl) (A961 5801 rfl)
  have ht : f961 4678 = q.tileX (W.block k t.1 (i + 1)) ∧ f961 6570 = q.gid (W.block k t.1 (i + 1)) ∧ f961 6572 = q.grem (W.block k t.1 (i + 1)) ∧ f961 6573 = ind (q.gid (W.block k t.1 (i + 1)) < q.pairs / q.group) := tile_x h hL hn rfl rfl (.inl (A961 5802 rfl)) (A961 5803 rfl) (A961 5804 rfl) (A961 5805 rfl) (A961 5806 rfl) (A961 5807 rfl) (A961 5808 rfl) (A961 5809 rfl) (A961 5811 rfl) (A961 5812 rfl) (A961 5813 rfl) (A961 5814 rfl) (A961 5815 rfl) (A961 5816 rfl) (A961 5817 rfl) (A961 5818 rfl) (A961 5819 rfl) (A961 5820 rfl)
  have k4678 : f961 4678 = q.tileX (W.block k t.1 (i + 1)) := ht.1
  have hb : f961 4688 = q.tileB (W.block k t.1 (i + 1)) ∧ f961 4690 = q.tileH (W.block k t.1 (i + 1)) := tile_hb h hL ht rfl rfl (A961 5810 rfl) (A961 5821 rfl) (A961 5822 rfl) (A961 5823 rfl) (A961 5824 rfl) (A961 5825 rfl) (A961 5826 rfl) (A961 5827 rfl) (A961 5828 rfl) (A961 5829 rfl) (A961 5830 rfl)
  have k4688 : f961 4688 = q.tileB (W.block k t.1 (i + 1)) := hb.1
  have k4690 : f961 4690 = q.tileH (W.block k t.1 (i + 1)) := hb.2
  have k6593 : f961 6593 = 1 := (A961 5832 rfl)
  refine Go.keep (b' := ([(6593, 1), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ heldV8 k q t)) (Keeps.app (a := [(6593, 1), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨congrArg some k6593, congrArg some k4690, congrArg some k4688, congrArg some k4678, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := noted) (n := 0) (o' := noted) rfl (by unfold noted; omega) (by unfold noted; omega)) rfl rfl (by unfold noted smBytes; omega) rfl rfl (by decide) fun v6594 => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1) % 2) (flip_ _) ?_
  refine Go.keep (b' := ([(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)] ++ heldV8 k q t)) (Keeps.app (a := [(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  exact cont _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem fin8a {po : Post} (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {z : Nat} {n m : Nat} {F : List Entry}
    (cont : ∀ m, Go po k d q t n 5838 m (([] ++ heldV8 k q t)) F) :
    Go po k d q t (n + 2) 5836 m (([(4649, (z + 1) % 2)] ++ heldV8 k q t))
      (⟨z + 1, 0, 0, .wait (sent 1) (odd z)⟩ ::
        ⟨z + 1, 0, 1, .bar 5837 2 416 false⟩ ::
        F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Go.wait h rfl rfl (opd_adr (o := sent 1) (n := 0) rfl rfl (by unfold sent; omega)) rfl rfl (by unfold sent smBytes; omega) rfl (par_odd (m := z) (by omega)) ?_
  refine Go.bar h (i := 2) rfl rfl rfl (by decide) (.inr ⟨rfl, rfl, by decide⟩) ?_
  refine Go.keep (b' := ([] ++ heldV8 k q t)) (Keeps.app (a := []) trivial (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) ?_
  exact cont _
end Lachesis.FA4Causal.V
