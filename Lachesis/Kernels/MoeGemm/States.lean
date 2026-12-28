import Kernels.MoeGemm.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

abbrev b0_197 {k : KLaunch} (t : Thread k) (G I P rk : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (144, I) :: (146, G) :: (145, (pre k G)) :: cnts k)

abbrev b0_205 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (153, 1) :: (154, 32) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: cnts k)

abbrev b0_257 {k : KLaunch} (t : Thread k) (G it i P rk : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (149, it) :: (151, i) :: (146, G) :: (155, (pre k G)) :: (198, (mbs k G)) :: cnts k)

abbrev b0_360 {k : KLaunch} (t : Thread k) (G it P rk μ ρ X Y a : Nat) : Regs :=
  ((0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (147, 0) :: (148, P) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: (298, (14 * G + 2 * a)) :: (299, (1024 * a + 384)) :: cnts k)

abbrev b0_275 {k : KLaunch} (t : Thread k) (P : Nat) : Regs :=
  [(14, 0), (147, 0), (148, P)]

abbrev b0_495 {k : KLaunch} (t : Thread k) (G it P rk μ ρ X Y a : Nat) : Regs :=
  ((299, (1024 * a + 1408)) :: (298, (14 * G + 2 * a + 2)) :: (148, (1 - P)) :: (147, 0) :: (0, rk) :: (5, (k.arg 1)) :: (14, 0) :: (127, t.1) :: (131, 4398048608256) :: (135, 4398048870400) :: (139, 4398048083968) :: (143, 4398048346112) :: (145, (pre k G)) :: (149, it) :: (154, G) :: (293, (128 * (ρ % (16 * μ) / 16))) :: (294, Y) :: (296, X) :: (297, (4096 * G + X)) :: cnts k)

abbrev b1_527 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (424, G) :: (422, (pre k G)) :: cnts k)

abbrev b1_528 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (427, 0) :: (426, P) :: (425, it) :: (429, i) :: (424, G) :: (422, (pre k G)) :: cnts k)

abbrev b1_600 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (427, 0) :: (426, P) :: cnts k)

abbrev b1_615 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a)) :: (427, 0) :: (426, P) :: cnts k)

abbrev b1_580 {k : KLaunch} (t : Thread k) (it : Nat) : Regs :=
  [(14, 1), (425, it)]

abbrev b2_940 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (765, G) :: (764, (pre k G)) :: cnts k)

abbrev b2_941 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (768, 0) :: (767, P) :: (766, it) :: (769, i) :: (765, G) :: (764, (pre k G)) :: cnts k)

abbrev b2_988 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: cnts k)

abbrev b2_989 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: (768, 0) :: (767, P) :: (816, (8 * a)) :: cnts k)

abbrev b2_1084 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((816, (8 * a + 8)) :: (767, (1 - P)) :: (768, 0) :: (14, 2) :: (16, (ln t)) :: (762, t.1) :: (763, (16 * (ln t))) :: (764, (pre k G)) :: (765, G) :: (766, it) :: cnts k)

abbrev b1_921 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((697, P) :: (694, 7) :: (14, 1) :: (418, ((if ln t < 8 then 576 + 512 * ln t else 0))) :: (421, ((if ln t < 8 then 4672 + 1024 * ln t else 0))) :: (423, t.1) :: (422, (pre k G)) :: (424, G) :: (425, it) :: (507, (128 * (it % 2))) :: (508, (adr t.1 (8 * (it % 2) + 213184))) :: (509, (8 * a + 4)) :: cnts k)

abbrev bR_1103 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (906, G) :: (904, (pre k G)) :: cnts k)

abbrev bR_1104 {k : KLaunch} (t : Thread k) (G it i P : Nat) : Regs :=
  ((14, 1) :: (905, t.1) :: (909, 0) :: (908, P) :: (907, it) :: (910, i) :: (906, G) :: (904, (pre k G)) :: cnts k)

abbrev bR_1151 {k : KLaunch} (t : Thread k) (G it P : Nat) : Regs :=
  ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 0) :: cnts k)

abbrev bR_1152 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: (908, P) :: (909, 0) :: (957, (8 * a)) :: cnts k)

abbrev bR_1208 {k : KLaunch} (t : Thread k) (G it P a : Nat) : Regs :=
  ((957, (8 * a + 8)) :: (908, (1 - P)) :: (909, 0) :: (14, 1) :: (905, t.1) :: (904, (pre k G)) :: (906, G) :: (907, it) :: cnts k)

abbrev b3_1251 {k : KLaunch} (t : Thread k) (G I w : Nat) : Regs :=
  ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1042, I) :: (1044, G) :: (1043, (pre k G)) :: cnts k)

abbrev b3_1259 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1049, 1) :: (1050, 32) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: cnts k)

abbrev b3_1311 {k : KLaunch} (t : Thread k) (G it i w : Nat) : Regs :=
  ((5, (k.arg 1)) :: (14, w) :: (17, (w - 4)) :: (1014, t.1) :: (1015, (2097152 * (w - 4))) :: (1029, 4398049132544) :: (1035, (adr t.1 (rowAt w (ln t)))) :: (1037, (adr t.1 ((rowAt w (ln t)) + 1024))) :: (1039, (adr t.1 ((rowAt w (ln t)) + 4096))) :: (1041, (adr t.1 ((rowAt w (ln t)) + 5120))) :: (1045, it) :: (1047, i) :: (1044, G) :: (1051, (pre k G)) :: (1094, (mbs k G)) :: cnts k)

end Lachesis.MoeGemm
