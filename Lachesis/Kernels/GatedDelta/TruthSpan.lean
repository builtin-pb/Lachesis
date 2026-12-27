import Kernels.GatedDelta.TruthRight

/-! # Where the shared addresses of the text lie

A signed interval for every register that an address is made of, and the lines that keep them. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

def rangeTab : List (List (Nat × Int × Int)) := [
  [(95,1024,1024), (97,0,383), (98,0,11)],
  [(129,1088,1088), (140,1104,1104), (169,1344,1344), (179,1328,1328), (181,1352,1352), (190,1360,1360), (192,1336,1336), (201,1392,1392), (203,1376,1376), (213,1400,1400), (222,1456,1456), (232,1488,1488), (234,1472,1472), (243,1504,1504), (245,1496,1496), (254,1520,1520)],
  [(256,1512,1512), (265,1536,1536), (267,1528,1528), (277,1544,1544), (293,0,4), (315,0,3), (321,0,16), (325,0,24512), (326,0,960), (327,0,991), (328,0,11264), (329,0,3072), (330,0,4095), (331,0,8190), (332,1024,9214), (334,0,7), (335,0,448), (336,0,479), (337,0,512), (338,0,4095), (339,0,64), (340,0,1), (341,(-8),8), (342,0,256), (343,0,1), (344,(-32),32), (345,0,56), (346,0,511), (347,0,4095), (348,0,8190), (349,1024,9214), (380,0,1), (381,0,191), (382,0,8), (383,0,975)],
  [(387,0,2), (391,1384,1384), (392,0,896), (393,0,56), (394,0,3584), (395,0,3647), (396,0,7294), (397,1024,8318), (398,1024,9214), (399,149504,157694), (400,1024,7264), (404,0,64), (405,0,4096), (406,0,4223), (407,1024,5247), (408,0,1950), (411,0,1024), (434,(-16),16), (435,1008,9230), (436,(-64),64), (437,960,9278), (438,944,9294), (439,1464,1464), (452,18688,19711), (453,0,112), (454,149504,157695), (455,0,64), (456,0,2048), (460,0,4), (478,0,2), (480,0,32), (481,1024,1056), (484,1,5), (485,0,1), (486,0,4), (494,0,32), (495,1024,1056), (498,1,5), (499,0,1)],
  [],
  [],
  [(775,0,1), (779,0,32), (780,1024,1056), (783,1,5), (784,0,1), (785,0,4), (793,0,32), (794,1024,1056), (797,1,5), (798,0,1), (805,0,16), (806,1024,1040), (809,1,3), (810,0,1), (811,0,2)],
  [(914,0,16384), (915,1024,25598), (916,149504,174078), (917,18688,21759), (918,0,112), (919,149504,174079), (920,149520,174094), (921,18690,21761), (922,0,112), (923,149504,174207), (972,149568,174142), (973,18696,21767), (974,0,112), (975,149504,174207), (976,149584,174158), (977,18698,21769), (978,0,112), (979,149504,174207), (980,0,16), (981,1024,1040), (984,1,3), (985,0,1)],
  [(1086,0,16384), (1087,1024,25598), (1088,149504,174078), (1089,18688,21759), (1090,0,112), (1091,149504,174079), (1092,149520,174094), (1093,18690,21761), (1094,0,112), (1095,149504,174207), (1144,149568,174142), (1145,18696,21767), (1146,0,112), (1147,149504,174207), (1148,149584,174158), (1149,18698,21769), (1150,0,112), (1151,149504,174207)],
  [(1152,0,2), (1153,0,16384), (1154,149504,174079)],
  [(1305,1024,23648), (1306,0,896), (1307,1024,24544), (1309,150528,174048), (1314,18816,21756), (1315,0,112), (1316,150528,174079), (1344,1024,23648), (1345,1024,24544), (1347,150528,174048), (1352,18816,21756), (1353,0,112), (1354,150528,174079), (1380,1024,17408), (1381,1024,21631), (1382,1024,23581), (1384,151552,174109), (1392,18944,21763), (1393,0,112), (1394,151552,174207)],
  [(1444,1024,19358), (1446,153600,171934), (1464,19200,21491), (1465,0,112), (1466,153600,172031), (1471,153632,171966), (1472,19204,21495), (1473,0,112), (1474,153600,172031)],
  [(1611,153600,174079), (1618,153600,174079)],
  [],
  [(1802,1024,25598), (1803,1008,25614), (1804,960,25662), (1805,944,25678)],
  [(1991,1024,25598), (1992,1008,25614), (1993,960,25662), (1994,944,25678)],
  [],
  [],
  [(2317,0,1), (2338,0,24512), (2339,0,448), (2340,0,40), (2341,0,511), (2342,0,12256), (2343,0,512), (2344,0,4096), (2345,0,5119), (2346,0,128), (2347,0,1), (2348,(-16),16), (2349,0,56), (2350,0,511), (2351,0,5119), (2352,0,10238), (2353,1024,11262), (2382,0,2)],
  [],
  [(2585,1344,1344), (2633,0,1), (2634,0,4), (2635,0,2), (2637,0,32), (2638,1024,1056), (2641,1,5), (2642,0,1)],
  [],
  [],
  [],
  [],
  [],
  [(3414,0,16), (3415,1024,1040), (3418,1,3), (3419,0,1), (3439,(-32),32)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(4424,0,8), (4425,1024,1032), (4428,1,2), (4429,0,1)],
  [],
  [(4624,0,16384), (4625,1024,27646), (4650,992,27678)],
  [],
  [(4937,0,1), (4940,0,3), (4963,0,24), (4964,1024,1048), (4966,1,4)],
  [(5097,0,1), (5098,0,3), (5103,0,24), (5104,1024,1048), (5106,1,4), (5107,0,1)],
  [],
  [],
  [],
  [],
  [(5700,0,1), (5708,0,2), (5710,0,1), (5712,0,3), (5731,0,1), (5732,0,2), (5733,0,1), (5734,0,3), (5735,0,24), (5736,1024,1048), (5738,1,4), (5739,0,1), (5741,0,8), (5742,1024,1032), (5745,1,2), (5746,0,1)],
  [],
  [],
  [(6100,0,16), (6101,1024,1040), (6104,1,3), (6105,0,1)],
  [(6192,0,8), (6193,1024,1032), (6196,1,2), (6197,0,1)],
  [],
  [(6460,0,1), (6461,0,3), (6463,0,2)],
  [(6553,0,24), (6554,1024,1048), (6562,1,4), (6563,0,1), (6564,0,3), (6569,0,49152), (6570,1024,50176), (6587,0,8), (6588,1024,1032), (6596,1,2), (6597,0,1), (6598,0,1), (6601,0,16384), (6602,1024,17408), (6603,1088,1096), (6618,0,16), (6619,1024,1040), (6627,1,3), (6628,0,1), (6629,0,2), (6633,0,32768), (6634,1024,33792), (6635,1120,1136), (6652,0,24), (6653,1024,1048)],
  [(6661,1,4), (6662,0,1), (6664,0,49152), (6665,1024,50176), (6684,0,8), (6685,1024,1032), (6693,1,2), (6694,0,1), (6696,0,16384), (6697,1024,17408), (6698,1088,1096), (6715,0,16), (6716,1024,1040), (6724,1,3), (6725,0,1), (6727,0,32768), (6728,1024,33792), (6729,1120,1136), (6762,0,24), (6763,1024,1048), (6770,0,49152), (6771,1024,50176), (6772,0,24), (6773,1024,1048), (6779,0,49152), (6780,1024,50176), (6781,0,24), (6782,1024,1048)],
  [(6785,0,8), (6786,1024,1032), (6797,0,16384), (6798,1024,17408), (6799,0,8), (6800,1024,1032), (6806,0,16384), (6807,1024,17408), (6808,0,8), (6809,1024,1032), (6812,0,16), (6813,1024,1040), (6822,0,32768), (6823,1024,33792), (6824,1120,1136), (6831,1,3), (6832,0,1), (6834,1,2), (6835,0,1), (6837,1,4), (6838,0,1), (6846,0,24), (6847,1024,1048), (6855,1,4), (6856,0,1), (6857,0,3), (6861,0,49152), (6862,1024,50176), (6881,0,8), (6882,1024,1032), (6890,1,2), (6891,0,1), (6892,0,1), (6894,0,16384), (6895,1024,17408), (6896,1088,1096)],
  [(6913,0,16), (6914,1024,1040), (6922,1,3), (6923,0,1), (6924,0,2), (6927,0,32768), (6928,1024,33792), (6929,1120,1136), (6956,0,24), (6957,1024,1048), (6971,0,49152), (6972,1024,50176), (6979,0,49152), (6980,1024,50176), (6983,0,8), (6984,1024,1032), (6995,0,16384), (6996,1024,17408), (6997,0,8), (6998,1024,1032), (7004,0,16384), (7005,1024,17408), (7006,0,8), (7007,1024,1032), (7010,0,16), (7011,1024,1040), (7024,0,32768), (7025,1024,33792), (7026,0,16), (7027,1024,1040), (7034,0,32768), (7035,1024,33792), (7036,0,16), (7037,1024,1040)],
  [(7040,1,3), (7041,0,1), (7043,1,2), (7044,0,1), (7046,1,4), (7047,0,1), (7053,0,24), (7054,1024,1048), (7062,1,4), (7063,0,1), (7064,0,3), (7069,0,49152), (7070,1024,50176), (7083,0,8), (7084,1024,1032), (7092,1,2), (7093,0,1), (7094,0,1), (7097,0,16384), (7098,1024,17408), (7099,1088,1096), (7110,0,16), (7111,1024,1040), (7119,1,3), (7120,0,1), (7121,0,2), (7125,0,32768), (7126,1024,33792), (7127,1120,1136), (7141,0,24), (7142,1024,1048), (7150,1,4), (7151,0,1), (7155,0,49152), (7156,1024,50176)],
  [(7169,0,8), (7170,1024,1032), (7178,1,2), (7179,0,1), (7181,0,16384), (7182,1024,17408), (7183,1088,1096), (7194,0,16), (7195,1024,1040), (7203,1,3), (7204,0,1), (7207,0,32768), (7208,1024,33792), (7209,1120,1136)],
  [(7336,0,4), (7337,0,4), (7354,0,1)],
  [(7460,0,383)],
  [(7557,0,32), (7558,1024,1056), (7561,1,5), (7562,0,1532), (7563,0,124), (7564,1024,1148), (7565,0,1024), (7566,1024,2172), (7569,0,32), (7570,1024,1056), (7573,1,5), (7574,0,1024), (7575,1024,2172), (7576,225792,226940), (7579,225920,227068), (7636,0,1), (7637,0,4), (7640,0,1), (7641,0,4), (7646,0,383)],
  [(7748,0,32), (7749,1024,1056), (7752,1,5), (7753,0,1), (7755,0,1532), (7756,0,124), (7757,1024,1148), (7758,0,1024), (7759,1024,2172), (7762,0,32), (7763,1024,1056), (7766,1,5), (7767,0,1), (7769,0,1024), (7770,1024,2172), (7771,225792,226940), (7774,225920,227068)],
  [(7837,0,383)],
  [(7939,0,32), (7940,1024,1056), (7943,1,5), (7944,0,1532), (7945,0,124), (7946,1024,1148), (7947,0,1024), (7948,1024,2172), (7951,0,32), (7952,1024,1056), (7955,1,5), (7956,0,1024), (7957,1024,2172), (7958,225792,226940), (7961,225920,227068), (8018,0,1), (8019,0,4), (8022,0,1), (8023,0,4), (8028,0,383)],
  [(8130,0,32), (8131,1024,1056), (8134,1,5), (8135,0,1), (8137,0,1532), (8138,0,124), (8139,1024,1148), (8140,0,1024), (8141,1024,2172), (8144,0,32), (8145,1024,1056), (8148,1,5), (8149,0,1), (8151,0,1024), (8152,1024,2172), (8153,225792,226940), (8156,225920,227068), (8168,0,1)],
  [(8224,0,383)],
  [(8325,0,32), (8326,1024,1056), (8329,1,5), (8330,0,1), (8331,0,4), (8333,0,1532), (8334,0,124), (8335,1024,1148), (8336,0,1024), (8337,1024,2172), (8340,0,32), (8341,1024,1056), (8344,1,5), (8345,0,1), (8346,0,4), (8348,0,1024), (8349,1024,2172), (8350,225792,226940), (8353,225920,227068), (8358,0,8), (8359,1024,1032), (8362,1,2), (8363,0,1)]]
/-- A selection and the comparison before it. -/
def ties : List Nat := [565, 579, 993, 1007, 1021, 1157, 2450, 2943, 3590, 4064, 4074, 4670, 4679, 5014, 5103, 5512, 5552, 5589, 5629, 5667, 5704, 5837, 5842, 5847, 5869, 5911, 5950, 6098, 6103, 6108, 6134, 6170, 6203, 6240, 6276, 6309, 6772, 6776, 6867, 6887, 7141, 7145, 7236, 7256, 7427, 7447, 7471]

/-- What is known of register `r` where line `p` reads it: at two lines it was set to 0 just before. -/
def rangeAt (p r : Nat) : Option (Int × Int) :=
  bif Nat.beq r 0 then some (0, 383)
  else bif Nat.beq p 459 && Nat.beq r 293 || Nat.beq p 5392 && Nat.beq r 6463 then some (0, 0)
  else (rangeTab[r / 128]?).bind (·.lookup r)

def sgn (n : Nat) : Int := let m := n % 4294967296; bif Nat.blt m 2147483648 then (m : Int) else (m : Int) - 4294967296

def srcR (p : Nat) : Src Nat → Option (Int × Int)
  | .reg r => rangeAt p r
  | .imm n => some (sgn n, sgn n)
  | .disp r 32 k => (rangeAt p r).map fun I => (I.1 + k, I.2 + k)
  | _ => none

def nn (I : Int × Int) : Bool := decide (0 ≤ I.1) && decide (I.2 < 4294967296)
def fillR (a b : Int × Int) : Int × Int :=
  let w := 2 ^ (b.2.toNat.log2 + 1)
  (((a.1.toNat / w * w : Nat) : Int), ((a.2.toNat / w * w + (w - 1) : Nat) : Int))

def aluR (o : AluOp) (xs : List (Int × Int)) : Option (Int × Int) :=
  match o, xs with
  | .mov, [a] => some a
  | .add 32, [a, b] => some (a.1 + b.1, a.2 + b.2)
  | .shl 32, [a, b] => bif decide (b.1 = b.2) && decide (0 ≤ b.1) && decide (b.1 < 32) then some (a.1 * (2 ^ b.1.toNat : Nat), a.2 * (2 ^ b.1.toNat : Nat)) else none
  | .madLo 32, [a, b, c] => bif decide (b.1 = b.2) && decide (0 ≤ b.1) then some (a.1 * b.1 + c.1, a.2 * b.1 + c.2) else none
  | .and 32, [a, b] => bif nn b then some (0, b.2) else none
  | .shr 32 false, [a, b] => bif nn a && decide (b.1 = b.2) && decide (0 ≤ b.1) && decide (b.1 < 32) then some (((a.1.toNat / 2 ^ b.1.toNat : Nat) : Int), ((a.2.toNat / 2 ^ b.1.toNat : Nat) : Int)) else none
  | .or 32, [a, b] | .xor 32, [a, b] => bif nn a && nn b then some (bif decide (b.2 ≤ a.2) then fillR a b else fillR b a) else none
  | .selp, [a, b, _] => some (min a.1 b.1, max a.2 b.2)
  | .setp .eq 32 false, [_, _] => some (0, 1)
  | _, _ => none

def within (J I : Int × Int) : Bool := decide (I.1 ≤ J.1) && decide (J.2 ≤ I.2)

noncomputable def tieR (p : Nat) (xs : List (Src Nat)) (I : Int × Int) : Bool :=
  ties.contains p && match xs, line (p - 1) with
  | [.imm a, .reg x, .reg c], (none, .alu (.setp .eq 32 false) c' [.reg x', .imm N]) =>
    Nat.beq c c' && Nat.beq x x' && !Nat.beq x c && (rangeAt p x).any fun J => decide (J.2 = (N : Int)) && decide (0 ≤ J.1) && within (sgn a, sgn a) I && decide (I.1 ≤ J.1) && decide (J.2 - 1 ≤ I.2) 
  | _, _ => false

/-- A line that sets `r` puts it in its interval. -/
noncomputable def putsR (r : Nat) (I : Int × Int) (p : Nat) : Bool :=
  match line p with
  | (none, .alu o _ xs) => detOp o && Nat.beq xs.length o.arity && ((((xs.mapM (srcR p)).bind (aluR o)).any (within · I)) || tieR p xs I)
  | _ => Nat.beq r 95

noncomputable def bucketOk (j : Nat) : Bool := (rangeTab[j]?).all fun l => l.all fun (r, I) => Nat.blt r regs && Nat.beq (r / 128) j && !Nat.beq r 0 && (defsOf r).all (putsR r I)

theorem buckets : (List.range' 0 66).all bucketOk = true := by decide +kernel

/-- The number is, up to a multiple of `2 ^ 32`, one of the interval. -/
def Fit (v : Nat) (I : Int × Int) : Prop := ∃ z c : Int, I.1 ≤ z ∧ z ≤ I.2 ∧ (v : Int) = z + 4294967296 * c

theorem Fit.wide {v I J} (h : Fit v J) (hw : within J I = true) : Fit v I := by
  obtain ⟨z, c, h1, h2, h3⟩ := h
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨z, c, by omega, by omega, h3⟩

theorem Fit.low {v I} (h : Fit v I) (hn : nn I = true) : I.1.toNat ≤ v % 4294967296 ∧ v % 4294967296 ≤ I.2.toNat ∧ 0 ≤ I.1 ∧ 0 ≤ I.2 ∧ I.2 < 4294967296 := by
  obtain ⟨z, c, h1, h2, h3⟩ := h
  simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at hn
  omega

theorem Fit.mk' {v : Nat} {a b : Nat} (h1 : a ≤ v % 4294967296) (h2 : v % 4294967296 ≤ b) : Fit v ((a : Int), (b : Int)) :=
  ⟨(v % 4294967296 : Nat), (v / 4294967296 : Nat), by simp only; omega, by simp only; omega, by omega⟩

theorem Fit.one {v I} (h : Fit v I) (e : I.1 = I.2) (h0 : 0 ≤ I.1) (h1 : I.1 < 4294967296) : v % 4294967296 = I.1.toNat := by
  obtain ⟨z, c, h1, h2, h3⟩ := h
  omega

theorem fit_sgn (n : Nat) : Fit n (sgn n, sgn n) := by
  have : sgn n = (n % 4294967296 : Nat) ∨ sgn n = (n % 4294967296 : Nat) - 4294967296 := by
    change (bif Nat.blt (n % 4294967296) 2147483648 then _ else _) = _ ∨ (bif Nat.blt (n % 4294967296) 2147483648 then _ else _) = _
    cases Nat.blt (n % 4294967296) 2147483648
    · exact .inr rfl
    · exact .inl rfl
  rcases this with h | h
  · exact ⟨_, (n / 4294967296 : Nat), le_rfl, le_rfl, by omega⟩
  · exact ⟨_, (n / 4294967296 : Nat) + 1, le_rfl, le_rfl, by omega⟩

theorem fill_ok {x y z : Nat} {a b : Int × Int} (hx : Fit x a) (hy : Fit y b) (ha : nn a = true) (hb : nn b = true)
    (hz : ∀ e, y % 4294967296 < 2 ^ e → z % 4294967296 / 2 ^ e = x % 4294967296 / 2 ^ e) : Fit z (fillR a b) := by
  obtain ⟨x1, x2, -⟩ := hx.low ha
  obtain ⟨y1, y2, -⟩ := hy.low hb
  unfold fillR
  have hl : b.2.toNat < 2 ^ (b.2.toNat.log2 + 1) := Nat.lt_log2_self
  have := hz (b.2.toNat.log2 + 1) (by omega)
  generalize 2 ^ (b.2.toNat.log2 + 1) = w at *
  have hw : 0 < w := by omega
  have l1 : a.1.toNat / w ≤ x % 4294967296 / w := Nat.div_le_div_right x1
  have l2 : x % 4294967296 / w ≤ a.2.toNat / w := Nat.div_le_div_right x2
  have m1 := Nat.mul_le_mul_right w l1
  have m2 := Nat.mul_le_mul_right w l2
  have d := Nat.div_add_mod' (z % 4294967296) w
  have m := Nat.mod_lt (z % 4294967296) hw
  rw [this] at d
  exact Fit.mk' (by omega) (by omega)

theorem or_top {x y e : Nat} (h : y % 4294967296 < 2 ^ e) : (x ||| y) % 2 ^ 32 / 2 ^ e = x % 4294967296 / 2 ^ e := by
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, show (2 : Nat) ^ 32 = 4294967296 from rfl, Nat.div_eq_of_lt h, Nat.or_zero]
theorem xor_top {x y e : Nat} (h : y % 4294967296 < 2 ^ e) : (x ^^^ y) % 2 ^ 32 / 2 ^ e = x % 4294967296 / 2 ^ e := by
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, show (2 : Nat) ^ 32 = 4294967296 from rfl, Nat.div_eq_of_lt h, Nat.xor_zero]

theorem Fit.modp {v : Nat} {I} (h : Fit v I) : Fit (v % 2 ^ 32) I := by
  obtain ⟨z, c, h1, h2, h3⟩ := h
  exact ⟨z, c - (v / 4294967296 : Nat), h1, h2, by omega⟩

theorem shift_small {y : Nat} {b : Int × Int} (hy : Fit y b) (h1 : b.1 = b.2) (h2 : 0 ≤ b.1) (h3 : b.1 < 32) : Nat.min (y % 2 ^ 32) 32 = b.1.toNat := by
  have := hy.one h1 h2 (by omega)
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl, this]
  exact Nat.min_eq_left (by omega)

theorem alu_fit {o : AluOp} {Is : List (Int × Int)} {ns : List Nat} {J} (h : List.Forall₂ Fit ns Is) (hj : aluR o Is = some J) : Fit (o.apply ns) J := by
  unfold aluR at hj
  split at hj
  case h_1 a => cases h with | cons h1 h => cases h; cases hj; exact h1
  case h_2 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h; cases hj
    obtain ⟨x, c, a1, a2, a3⟩ := h1
    obtain ⟨y, c', b1, b2, b3⟩ := h2
    exact Fit.modp ⟨x + y, c + c', by simp only; omega, by simp only; omega, by push_cast; omega⟩
  case h_3 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h
    rw [cond_eq_ite] at hj
    split at hj
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      cases hj
      obtain ⟨x, c, a1, a2, a3⟩ := h1
      simp only [AluOp.apply]
      rw [shift_small h2 hg.1.1 hg.1.2 hg.2, Nat.shiftLeft_eq]
      refine Fit.modp ⟨x * (2 ^ b.1.toNat : Nat), c * (2 ^ b.1.toNat : Nat), ?_, ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right a1 (by positivity)
      · exact mul_le_mul_of_nonneg_right a2 (by positivity)
      · rw [Nat.cast_mul, a3]; ring
    · cases hj
  case h_4 a b e =>
    cases h with | cons h1 h => cases h with | cons h2 h => cases h with | cons h3 h => 
    cases h
    rw [cond_eq_ite] at hj
    split at hj
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      cases hj
      obtain ⟨x, c, a1, a2, a3⟩ := h1
      obtain ⟨y, c', b1, b2, b3⟩ := h2
      obtain ⟨z, c'', e1, e2, e3⟩ := h3
      obtain rfl : y = b.1 := by omega
      refine Fit.modp ⟨x * b.1 + z, c * b.1 + x * c' + 4294967296 * c * c' + c'', ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right a1 hg.2; simp only; omega
      · have := mul_le_mul_of_nonneg_right a2 hg.2; simp only; omega
      · push_cast; rw [a3, b3, e3]; ring
    · cases hj
  case h_5 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h
    rw [cond_eq_ite] at hj
    split at hj
    · rename_i hg
      cases hj
      obtain ⟨-, y2, -, h0, h5⟩ := h2.low hg
      have : ((0 : Int), b.2) = (((0 : Nat) : Int), ((b.2.toNat : Nat) : Int)) := by rw [Int.toNat_of_nonneg h0]; rfl
      rw [this]
      refine Fit.mk' (Nat.zero_le _) ?_
      simp only [AluOp.apply]
      rw [Nat.and_mod_two_pow, show (2 : Nat) ^ 32 = 4294967296 from rfl]
      have : ∀ u v : Nat, (u &&& v) % 4294967296 ≤ v := fun u v => (Nat.mod_le _ _).trans Nat.and_le_right
      exact (this _ _).trans y2
    · cases hj
  case h_6 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h
    rw [cond_eq_ite] at hj
    split at hj
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      cases hj
      obtain ⟨x1, x2, -⟩ := h1.low hg.1.1.1
      simp only [AluOp.apply, Bool.false_eq_true, ite_false]
      rw [shift_small h2 hg.1.1.2 hg.1.2 hg.2, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 32 = 4294967296 from rfl]
      have hm : ∀ u : Nat, u % 4294967296 / 2 ^ b.1.toNat % 4294967296 = u % 4294967296 / 2 ^ b.1.toNat := fun u =>
        Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by decide)))
      exact Fit.mk' (by rw [hm]; exact Nat.div_le_div_right x1) (by rw [hm]; exact Nat.div_le_div_right x2)
    · cases hj
  case h_7 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h
    rw [cond_eq_ite] at hj
    split at hj
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      cases hj
      simp only [AluOp.apply]
      rw [cond_eq_ite]
      split
      · exact fill_ok h1 h2 hg.1 hg.2 fun e he => by rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod]; exact or_top he
      · exact fill_ok h2 h1 hg.2 hg.1 fun e he => by rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod, Nat.or_comm]; exact or_top he
    · cases hj
  case h_8 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h
    rw [cond_eq_ite] at hj
    split at hj
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      cases hj
      simp only [AluOp.apply]
      rw [cond_eq_ite]
      split
      · exact fill_ok h1 h2 hg.1 hg.2 fun e he => by rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod]; exact xor_top he
      · exact fill_ok h2 h1 hg.2 hg.1 fun e he => by rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod, Nat.xor_comm]; exact xor_top he
    · cases hj
  case h_9 a b e =>
    cases h with | cons h1 h => cases h with | cons h2 h => cases h with | cons h3 h => 
    cases h; cases hj
    simp only [AluOp.apply]
    split
    · exact h2.wide (by simp [within])
    · exact h1.wide (by simp [within])
  case h_10 a b =>
    cases h with | cons h1 h => cases h with | cons h2 h => 
    cases h; cases hj
    simp only [AluOp.apply]
    split
    · exact ⟨1, 0, by simp, by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp, by simp⟩
  case h_11 => cases hj

end Lachesis.GatedDelta
