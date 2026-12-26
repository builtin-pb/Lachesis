import Kernels.MoeGemmSecond.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

abbrev b0_164 {k : KLaunch} (t : Thread k) (G I P rk : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (111, I), (112, G), (115, (pre k G))]

abbrev b0_172 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (120, 1), (121, 32), (116, it), (118, i), (112, G), (122, (pre k G))]

abbrev b0_186 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (116, it), (118, i), (112, G), (122, (pre k G)), (127, (mbs k G))]

abbrev b0_208 {k : KLaunch} (t : Thread k) (G it P rk μ ρ ω X Y a : Nat) : Regs :=
  [(0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]

abbrev b0_383 {k : KLaunch} (t : Thread k) (P rk : Nat) : Regs :=
  [(12, rk), (15, 0), (113, 0), (114, P)]

abbrev b0_377 {k : KLaunch} (t : Thread k) (G it P rk μ ρ ω X Y a : Nat) : Regs :=
  [(147, (4 * G + 2 * a + 2)), (148, (1024 * a + 1408)), (114, (1 - P)), (113, 0), (0, rk), (5, (k.arg 1)), (11, (k.arg 0)), (12, rk), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))]

abbrev b1_485 {k : KLaunch} (t : Thread k) (G I P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (382, 0), (383, P), (379, I), (384, G), (380, (pre k G))]

abbrev b1_488 {k : KLaunch} (t : Thread k) (G it i I P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (382, 0), (383, P), (379, I), (385, it), (387, i), (384, G), (380, (pre k G))]

abbrev b1_514 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (382, 0), (383, P)]

abbrev b1_529 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a)), (382, 0), (383, P)]

abbrev b1_502 {k : KLaunch} (t : Thread k) (I : Nat) : Regs :=
  [(15, 1), (379, I)]

abbrev b2_858 {k : KLaunch} (t : Thread k) (G I : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (680, I), (683, G), (679, (pre k G))]

abbrev b2_861 {k : KLaunch} (t : Thread k) (G it i : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (684, it), (686, i), (683, G), (679, (pre k G))]

abbrev b2_875 {k : KLaunch} (t : Thread k) (G it : Nat) : Regs :=
  [(11, (k.arg 0)), (15, 2), (17, (ln t)), (673, t.1), (676, (adr t.1 (16 * (ln t)))), (681, (adr t.1 (16 * (ln t) + 204800))), (682, (adr t.1 (16 * (ln t) + 208896))), (679, (pre k G)), (683, G), (684, it)]

abbrev b1_835 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  [(608, P), (605, 7), (11, (k.arg 0)), (15, 1), (375, ((if ln t < 8 then 576 + 512 * ln t else 0))), (378, ((if ln t < 8 then 4672 + 1024 * ln t else 0))), (381, t.1), (380, (pre k G)), (384, G), (385, it), (418, (128 * (it % 2))), (419, (adr t.1 (8 * (it % 2) + 213184))), (420, (8 * a + 4))]

abbrev b3_1085 {k : KLaunch} (t : Thread k) (G I w : Nat) : Regs :=
  [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (868, I), (867, G), (869, (pre k G))]

abbrev b3_1093 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (874, 1), (875, 32), (870, it), (872, i), (867, G), (876, (pre k G))]

abbrev b3_1107 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  [(5, (k.arg 1)), (11, (k.arg 0)), (15, w), (18, (w - 4)), (839, t.1), (840, (2097152 * (w - 4))), (854, 4398049132544), (860, (adr t.1 (rowAt w (ln t)))), (862, (adr t.1 ((rowAt w (ln t)) + 1024))), (864, (adr t.1 ((rowAt w (ln t)) + 4096))), (866, (adr t.1 ((rowAt w (ln t)) + 5120))), (870, it), (872, i), (867, G), (876, (pre k G)), (881, (mbs k G))]

end Lachesis.MoeGemmSecond
