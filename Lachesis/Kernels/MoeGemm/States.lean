import Kernels.MoeGemm.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

abbrev b0_164 {k : KLaunch} (t : Thread k) (G I P rk : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (111, I), (112, G), (115, (pre k G))]

abbrev b0_172 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i), (112, G), (122, (pre k G))]

abbrev b0_186 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it), (118, i), (112, G), (122, (pre k G)), (127, (mbs k G))]

abbrev b0_210 {k : KLaunch} (t : Thread k) (G it P rk μ ρ X Y a : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (115, (pre k G)), (116, it), (121, G), (144, (128 * (ρ % (16 * μ) / 16))), (145, Y), (147, X), (148, (4096 * G + X)), (149, (14 * G + 2 * a)), (150, (1024 * a + 384))]

abbrev b0_385 {k : KLaunch} (t : Thread k) (P rk : Nat) : Regs :=
  [(12, rk), (15, 0), (113, 0), (114, P)]

abbrev b0_379 {k : KLaunch} (t : Thread k) (G it P rk μ ρ X Y a : Nat) : Regs :=
  [(149, (14 * G + 2 * a + 2)), (150, (1024 * a + 1408)), (114, (1 - P)), (113, 0), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (144, (128 * (ρ % (16 * μ) / 16))), (145, Y), (147, X), (148, (4096 * G + X))]

abbrev b1_487 {k : KLaunch} (t : Thread k) (G I P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (386, G), (382, (pre k G))]

abbrev b1_490 {k : KLaunch} (t : Thread k) (G it i I P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (384, 0), (385, P), (381, I), (387, it), (389, i), (386, G), (382, (pre k G))]

abbrev b1_516 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (384, 0), (385, P)]

abbrev b1_531 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a)), (384, 0), (385, P)]

abbrev b1_504 {k : KLaunch} (t : Thread k) (I : Nat) : Regs :=
  [(15, 1), (381, I)]

abbrev b2_856 {k : KLaunch} (t : Thread k) (G I P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (677, I), (681, G), (678, (pre k G))]

abbrev b2_859 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (679, 0), (680, P), (682, it), (684, i), (681, G), (678, (pre k G))]

abbrev b2_868 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P)]

abbrev b2_869 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it), (679, 0), (680, P), (693, (8 * a))]

abbrev b2_965 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  [(680, (1 - P)), (679, 0), (693, (8 * a + 8)), (11, (k.arg 0)), (15, 2), (17, (ln t)), (675, t.1), (676, (16 * (ln t))), (678, (pre k G)), (681, G), (682, it)]

abbrev b1_837 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  [(610, P), (607, 7), (11, (k.arg 0)), (15, 1), (377, ((if ln t < 8 then 576 + 512 * ln t else 0))), (380, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (383, t.1), (382, (pre k G)), (386, G), (387, it), (420, (128 * (it % 2))), (421, (adr t.1 (8 * (it % 2) + 213184))), (422, (8 * a + 4))]

abbrev b3_1008 {k : KLaunch} (t : Thread k) (G I w : Nat) : Regs :=
  [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (814, I), (813, G), (815, (pre k G))]

abbrev b3_1016 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (820, 1), (821, 32), (816, it), (818, i), (813, G), (822, (pre k G))]

abbrev b3_1030 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (785, t.1), (786, (2097152 * (w - 4))), (800, 4398049132544), (806, (adr t.1 (rowAt w (ln t)))), (808, (adr t.1 ((rowAt w (ln t)) + 1024))), (810, (adr t.1 ((rowAt w (ln t)) + 4096))), (812, (adr t.1 ((rowAt w (ln t)) + 5120))), (816, it), (818, i), (813, G), (822, (pre k G)), (827, (mbs k G))]

end Lachesis.MoeGemm
