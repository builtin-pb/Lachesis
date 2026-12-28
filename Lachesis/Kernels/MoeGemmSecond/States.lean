import Kernels.MoeGemmSecond.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

abbrev b0_197 {k : KLaunch} (t : Thread k) (G I P rk : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (144, I) :: (146, G) :: (145, (pre k G)) :: cnts k)

abbrev b0_205 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k)

abbrev b0_257 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: (198, (mbs k G)) :: cnts k)

abbrev b0_358 {k : KLaunch} (t : Thread k) (G it P rk μ ρ ω X Y a : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (292, (128 * (ρ % (16 * μ) / ω))) :: (293, Y) :: (294, X) :: (295, (7168 * G + X)) :: (296, (4 * G + 2 * a)) :: (297, (1024 * a + 384)) :: cnts k)

abbrev b0_274 {k : KLaunch} (t : Thread k) (P : Nat) : Regs :=
  [(14, 0), (147, 0), (148, P)]

abbrev b0_493 {k : KLaunch} (t : Thread k) (G it P rk μ ρ ω X Y a : Nat) : Regs :=
  ((297, (1024 * a + 1408)) :: (296, (4 * G + 2 * a + 2)) :: (148, (1 - P)) :: (147, 0) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (292, (128 * (ρ % (16 * μ) / ω))) :: (293, Y) :: (294, X) :: (295, (7168 * G + X)) :: cnts k)

abbrev b1_525 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (422, G) :: (420, (pre k G)) :: cnts k)

abbrev b1_526 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (425, 0) :: (424, P) :: (423, it) :: (427, i) :: (422, G) :: (420, (pre k G)) :: cnts k)

abbrev b1_598 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (425, 0) :: (424, P) :: cnts k)

abbrev b1_613 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a)) :: (425, 0) :: (424, P) :: cnts k)

abbrev b1_578 {k : KLaunch} (t : Thread k) (it : Nat) : Regs :=
  [(14, 1), (423, it)]

abbrev b2_938 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (760, t.1) :: (761, (16 * (ln t))) :: (766, 0) :: (765, P) :: (764, it) :: (763, G) :: (762, (pre k G)) :: cnts k)

abbrev b2_939 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (760, t.1) :: (761, (16 * (ln t))) :: (766, 0) :: (765, P) :: (764, it) :: (767, i) :: (763, G) :: (762, (pre k G)) :: cnts k)

abbrev b2_986 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (760, t.1) :: (761, (16 * (ln t))) :: (762, (pre k G)) :: (763, G) :: (764, it) :: (766, 0) :: (765, P) :: cnts k)

abbrev b2_987 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (760, t.1) :: (761, (16 * (ln t))) :: (762, (pre k G)) :: (763, G) :: (764, it) :: (766, 0) :: (765, P) :: (814, (8 * a)) :: cnts k)

abbrev b2_1082 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((814, (8 * a + 8)) :: (765, (1 - P)) :: (766, 0) :: (14, 2) :: (16, (ln t)) :: (760, t.1) :: (761, (16 * (ln t))) :: (762, (pre k G)) :: (763, G) :: (764, it) :: cnts k)

abbrev b1_919 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((695, P) :: (692, 7) :: (14, 1) :: (416, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (419, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (421, t.1) :: (420, (pre k G)) :: (422, G) :: (423, it) :: (505, (128 * (it % 2))) :: (506, (adr t.1 (8 * (it % 2) + 213184))) :: (507, (8 * a + 4)) :: cnts k)

abbrev bR_1101 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (903, t.1) :: (907, 0) :: (906, P) :: (905, it) :: (904, G) :: (902, (pre k G)) :: cnts k)

abbrev bR_1102 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  ((14, 1) :: (903, t.1) :: (907, 0) :: (906, P) :: (905, it) :: (908, i) :: (904, G) :: (902, (pre k G)) :: cnts k)

abbrev bR_1149 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (903, t.1) :: (902, (pre k G)) :: (904, G) :: (905, it) :: (906, P) :: (907, 0) :: cnts k)

abbrev bR_1150 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((14, 1) :: (903, t.1) :: (902, (pre k G)) :: (904, G) :: (905, it) :: (906, P) :: (907, 0) :: (955, (8 * a)) :: cnts k)

abbrev bR_1206 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((955, (8 * a + 8)) :: (906, (1 - P)) :: (907, 0) :: (14, 1) :: (903, t.1) :: (902, (pre k G)) :: (904, G) :: (905, it) :: cnts k)

abbrev b3_1249 {k : KLaunch} (t : Thread k) (G I w : Nat) : Regs :=
  ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1040, I) :: (1042, G) :: (1041, (pre k G)) :: cnts k)

abbrev b3_1257 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1047, 1) :: (1048, 32) :: (1043, it) :: (1045, i) :: (1042, G) :: (1049, (pre k G)) :: cnts k)

abbrev b3_1309 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1012, t.1) :: (1013, (2097152 * (w - 4))) :: (1027, 4398049132544) :: (1033, (adr t.1 (rowAt w (ln t)))) :: (1035, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1043, it) :: (1045, i) :: (1042, G) :: (1049, (pre k G)) :: (1092, (mbs k G)) :: cnts k)

end Lachesis.MoeGemmSecond
