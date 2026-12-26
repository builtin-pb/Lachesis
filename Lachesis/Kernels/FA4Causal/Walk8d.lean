import Kernels.FA4Causal.Walk8c

/-! # Warps 8 to 11: the log-sum-exp, the end of a tile, and of all

A script wrote the steps.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem lse8a (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {i L : Nat} (hL : L < q.nblocks) {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 5769 m (([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) ++ fr [4753, 6049, 6050, 6052, 6533] f) F) :
    Go k d q t (n + 21) 5748 m (([(6517, rowOf (wp t) (ln t)), (4649, (i + 1) % 2), (4752, i % 2), (4754, i % 2), (4688, q.tileB L), (4690, q.tileH L), (4755, AluOp.apply (.not 32) [q.tileX L])] ++ held8 k q t) ++ fr [4753, 5578, 5579, 5582, 6049, 6050, 6052] f)
      (F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1) % 2) (flip_ _) ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1 + 1) % 2) (flip_ _) ?_
  refine Go.seg h 19 [4649, 4754, 6517, 4649, 4752, 4754, 4688, 4690, 4755, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 5578, 5579, 5582, 6049, 6050, 6052] [5750, 5751, 5752, 5753, 5754, 5755, 5756, 5757, 5763, 5764, 5765, 5766, 5767, 5768] [6528, 6533, 6535, 6539] rfl (by decide +kernel) ?_
  rintro f1 ⟨e5750, e5751, e5752, e5753, e5754, e5755, e5756, e5757, e5763, e5764, e5765, e5766, e5767, e5768, -⟩
  have k6528 : f1 6528 = q.row0 L := row0_ h hL rfl rfl e5756 e5757
  have k6535 : f1 6535 = ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries) := out_ h hR k6528 e5763 rfl e5764
  have k6539 : f1 6539 = lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64 := lse_ h hR (tileB_small h hL) e5750 e5751 e5752 e5753 e5754 e5755 k6528 e5765 e5766 e5767 e5768
  refine Go.slim [6528, 6533, 6535, 6539, 4649, 4754, 6517, 4649, 4752, 4754, 4688, 4690, 4755, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 5578, 5579, 5582, 6049, 6050, 6052] [4753, 6049, 6050, 6052, 6533] rfl (by decide +kernel) (b' := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨congrArg some k6539, congrArg some k6535, congrArg some k6528, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f2 => ?_
  refine Go.slim [6539, 6535, 6528, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6049, 6050, 6052, 6533] [4753, 6049, 6050, 6052, 6533] rfl (by decide +kernel) (b' := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6535, ind (¬q.row0 L + rowOf (wp t) (ln t) < q.queries)), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f3 => cont _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem lse8b (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {i L : Nat} {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 5780 m (([(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) ++ fr [4753, 6545] f) F) :
    Go k d q t (n + 9) 5771 m (([(6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (6528, q.row0 L), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) ++ fr [4753, 6049, 6050, 6052] f)
      (F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Go.seg h 9 [6539, 6528, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6049, 6050, 6052] [5771, 5777, 5778, 5779] [6545, 6548] rfl (by decide +kernel) ?_
  rintro f1 ⟨e5771, e5777, e5778, e5779, -⟩
  have k6540 : f1 6540 = rowOf (wp t) (ln t) := cvt_row' hR e5771
  have k6548 : f1 6548 = ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries) := out2_ h hR rfl e5777 e5778 k6540 e5779
  refine Go.slim [6545, 6548, 6539, 6528, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6049, 6050, 6052] [4753, 6545] rfl (by decide +kernel) (b' := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨congrArg some k6548, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f2 => ?_
  refine Go.slim [6548, 6539, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753, 6545] [4753, 6545] rfl (by decide +kernel) (b' := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6548, ind (¬q.row0 L + rowOf (wp t) (ln t) + 128 < q.queries)), (6539, lseW q (q.tileB L) (q.tileH L) (q.row0 L + rowOf (wp t) (ln t)) % 2 ^ 64), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f3 => cont _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem end8 (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {i N : Nat} (hi : i < W.T) {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 5835 m (([(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)] ++ held8 k q t) ++ fr [4753] f) F) :
    Go k d q t (n + 53) 5782 m (([(4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) ++ fr [4753] f)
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
  refine Go.seg h 33 [6563, 6563, 6562, 6561, 6560, 6560, 6559, 6558, 6557, 6557, 6556, 6555, 6554, 6553, 6552, 6551, 6550, 6549, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [5800, 5801, 5802, 5803, 5804, 5805, 5806, 5807, 5808, 5809, 5810, 5811, 5812, 5813, 5814, 5815, 5816, 5817, 5818, 5819, 5820, 5821, 5822, 5823, 5824, 5825, 5826, 5827, 5828, 5829, 5830, 5832] [4678, 4688, 4690, 6593] rfl (by decide +kernel) ?_
  rintro f1 ⟨e5800, e5801, e5802, e5803, e5804, e5805, e5806, e5807, e5808, e5809, e5810, e5811, e5812, e5813, e5814, e5815, e5816, e5817, e5818, e5819, e5820, e5821, e5822, e5823, e5824, e5825, e5826, e5827, e5828, e5829, e5830, e5832, -⟩
  obtain ⟨hn, hL⟩ : f1 6565 = W.block k t.1 (i + 1) ∧ W.block k t.1 (i + 1) < q.nblocks := crd_block (c := t.1) h hW hi e5800 e5801
  have ht : f1 4678 = q.tileX (W.block k t.1 (i + 1)) ∧ f1 6570 = q.gid (W.block k t.1 (i + 1)) ∧ f1 6572 = q.grem (W.block k t.1 (i + 1)) ∧ f1 6573 = ind (q.gid (W.block k t.1 (i + 1)) < q.pairs / q.group) := tile_x h hL hn rfl rfl (.inl e5802) e5803 e5804 e5805 e5806 e5807 e5808 e5809 e5811 e5812 e5813 e5814 e5815 e5816 e5817 e5818 e5819 e5820
  have k4678 : f1 4678 = q.tileX (W.block k t.1 (i + 1)) := ht.1
  have hb : f1 4688 = q.tileB (W.block k t.1 (i + 1)) ∧ f1 4690 = q.tileH (W.block k t.1 (i + 1)) := tile_hb h hL ht rfl rfl e5810 e5821 e5822 e5823 e5824 e5825 e5826 e5827 e5828 e5829 e5830
  have k4688 : f1 4688 = q.tileB (W.block k t.1 (i + 1)) := hb.1
  have k4690 : f1 4690 = q.tileH (W.block k t.1 (i + 1)) := hb.2
  have k6593 : f1 6593 = 1 := e5832
  refine Go.slim [4678, 4688, 4690, 6593, 6563, 6563, 6562, 6561, 6560, 6560, 6559, 6558, 6557, 6557, 6556, 6555, 6554, 6553, 6552, 6551, 6550, 6549, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(6593, 1), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)] ++ held8 k q t) (Keeps.app (a := [(6593, 1), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2), (4752, i % 2)]) ⟨congrArg some k6593, congrArg some k4690, congrArg some k4688, congrArg some k4678, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f2 => ?_
  refine Go.arrive h rfl rfl (.inr rfl) (opd_adr (o := noted) (n := 0) (o' := noted) rfl (by unfold noted; omega) (by unfold noted; omega)) rfl rfl (by unfold noted smBytes; omega) rfl rfl (by decide) fun v6594 => ?_
  refine Flow.Go.alu T rfl rfl rfl rfl rfl (w := (i + 1) % 2) (flip_ _) ?_
  refine Go.slim [4752, 6594, 6593, 4690, 4688, 4678, 6553, 4649, 4754, 4752, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751, 4753] [4753] rfl (by decide +kernel) (b' := [(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)] ++ held8 k q t) (Keeps.app (a := [(4752, (i + 1) % 2), (4690, q.tileH (W.block k t.1 (i + 1))), (4688, q.tileB (W.block k t.1 (i + 1))), (4678, q.tileX (W.block k t.1 (i + 1))), (6553, flagOf (W.resp i)), (4649, (i + 1 + 1) % 2), (4754, (i + 1) % 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f3 => cont _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem fin8a (h : Setup k d q) (hW : W.Lawful k q t.1) (hw : 8 ≤ wp t ∧ wp t < 12) {z : Nat} {n m : Nat} {f : Nat → Nat} {F : List Entry}
    (cont : ∀ f m, Go k d q t n 5838 m (([] ++ held8 k q t) ++ fr [] f) F) :
    Go k d q t (n + 2) 5836 m (([(4649, (z + 1) % 2)] ++ held8 k q t) ++ fr [] f)
      (⟨z + 1, 0, 0, .wait (sent 1) (odd z)⟩ ::
        ⟨z + 1, 0, 1, .bar 5837 2 416 false⟩ ::
        F) := by
  have T := h.text t
  have hx : 256 ≤ t.2.val ∧ t.2.val < 384 := by have h1 : 8 ≤ t.2.val / 32 := hw.1; have h2 : t.2.val / 32 < 12 := hw.2; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have hR := row_lt (wp t) hl
  refine Go.wait h rfl rfl (opd_adr (o := sent 1) (n := 0) rfl rfl (by unfold sent; omega)) rfl rfl (by unfold sent smBytes; omega) rfl (par_odd (m := z) (by omega)) ?_
  refine Go.bar h (i := 2) rfl rfl rfl (by decide) (.inr ⟨rfl, rfl, by decide⟩) ?_
  refine Go.slim [6595, 4649, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 78, 87, 104, 105, 114, 119, 136, 4642, 4643, 4644, 4645, 4651, 4658, 4659, 4682, 4683, 4700, 4701, 4702, 4703, 4706, 4709, 4728, 4729, 4734, 4735, 4737, 4718, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4733, 4745, 4746, 4747, 4748, 4749, 4750, 4751] [] rfl (by decide +kernel) (b' := [] ++ held8 k q t) (Keeps.app (a := []) trivial (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)) fun f1 => cont _ _
end Lachesis.FA4Causal
