import Kernels.GemmListener.StoringScales
import Kernels.GemmListener.StoringLines
import Kernels.GemmListener.Storing0
import Kernels.GemmListener.Storing1
import Kernels.GemmListener.Storing2
import Kernels.GemmListener.Storing3

/-! # The storing warps: the parts of a square joined

Written by `scripts/storing.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

variable {C : Nat → Nat}

abbrev sHead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2))]

abbrev sRead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (960, (v % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl)]

abbrev sRow {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1065, u), (1066, r)]

abbrev sA0 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1121, (adr (rk k t.1) (8 * (v % 4) + 240))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0))]

abbrev sB0 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l), (1158, (ind (31 < l)))]

abbrev sC1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l), (1277, (ind (field k 1304 1 = 0)))]

abbrev sA1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l)]

abbrev sB1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l), (1280, (ind (31 < l)))]

abbrev sC2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l), (1399, (ind (field k 1304 1 = 0)))]

abbrev sA2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l)]

abbrev sB2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l), (1402, (ind (31 < l)))]

abbrev sC3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l), (1521, (ind (field k 1304 1 = 0)))]

abbrev sA3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (952, (v % 4)), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1066, r), (1108, (C 31)), (1120, (adr (rk k t.1) (8 * (v % 4)))), (1125, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1126, (C 30)), (1127, (C 29)), (1128, (C 28)), (1129, (C 27)), (1130, (C 26)), (1131, (C 25)), (1132, (C 24)), (1133, (C 23)), (1134, (C 22)), (1135, (C 21)), (1136, (C 20)), (1137, (C 19)), (1138, (C 18)), (1139, (C 17)), (1140, (C 16)), (1141, (C 15)), (1142, (C 14)), (1143, (C 13)), (1144, (C 12)), (1145, (C 11)), (1146, (C 10)), (1147, (C 9)), (1148, (C 8)), (1149, (C 7)), (1150, (C 6)), (1151, (C 5)), (1152, (C 4)), (1153, (C 3)), (1154, (C 2)), (1155, (C 1)), (1156, (C 0)), (1157, l)]

abbrev sB3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (972, (ind (more (a v) = true))), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1055, (ownRow k t.1 a v)), (1056, (firstCol k t.1 a v)), (1524, (ind (31 < l))), (1561, ((v % 4) + 1))]

abbrev sEnd {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (222, 0), (281, (field k 1968 4)), (936, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (939, l), (940, l), (941, (((p + l / 32 * 2097152) % 4294967296))), (946, (adr (rk k t.1) (4 * l))), (951, 4398046774912), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (958, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (959, (v / 4 % 2)), (961, (v / 2 % 2)), (973, dn), (974, dc), (975, sl), (1054, ((v % 2) + 1)), (1561, ((v % 4) + 1)), (1647, (ind (v % 4 = 3))), (1648, (ind (v % 2 = 1))), (1649, (ind (more (a v) = true)))]

theorem quarter0 (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1524 (m + 3) 2 q1 (sC1 t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 113) 1420 m 2 q1 (sA0 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 0 m 1425 1506 1513 ++ (copied k t.1 (4 + l / 32) a v 0 (m + 2) 1517 1523 ++ F)) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1514 (m + 2) 2 q1 (sB0 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 0 (m + 2) 1517 1523 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b00 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b01 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  exact fun q1 hp hr => by
    simp only [scaled, e1, e2, eq_self, show ¬(0 : Nat) = 3 by decide, ite_true, ite_false]
    refine Go.mono (n := n + 14 + 95) ?_ (by omega)
    exact sto_a0 h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by rw [← hC2]; exact tail q2 hp2 hr2

theorem quarter1 (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1635 (m + 3) 2 q1 (sC2 t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 121) 1524 m 2 q1 (sC1 t a v l p dn dc sl r u q1.col) (scales k v 1 m 1525 ++ (scaled k t.1 (4 + l / 32) (l % 32) a v 1 m 1535 1616 1623 ++ (copied k t.1 (4 + l / 32) a v 1 (m + 2) 1628 1634 ++ F))) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1624 (m + 2) 2 q1 (sB1 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 1 (m + 2) 1628 1634 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b10 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b11 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  have mid : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 112) 1533 m 2 q1 (sA1 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 1 m 1535 1616 1623 ++ (copied k t.1 (4 + l / 32) a v 1 (m + 2) 1628 1634 ++ F)) := fun q1 hp hr => by
    simp only [scaled, e1, e2, eq_self, show ¬(1 : Nat) = 0 by decide, show ¬(1 : Nat) = 3 by decide, ite_true, ite_false]
    refine Go.mono (n := n + 14 + 92) ?_ (by omega)
    exact sto_a1 h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by rw [← hC2]; exact tail q2 hp2 hr2
  intro q1 hp hr
  unfold scales
  by_cases h1 : field k 1304 1 = 0
  · rw [ite_eq_right (show ¬field k 1304 1 = 1 by omega)]
    exact (sto_c10 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)
  · rw [ite_eq_left (show field k 1304 1 = 1 by have := h.host.each.2; omega)]
    exact (sto_c11 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)

theorem quarter2 (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1746 (m + 3) 2 q1 (sC3 t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 121) 1635 m 2 q1 (sC2 t a v l p dn dc sl r u q1.col) (scales k v 2 m 1636 ++ (scaled k t.1 (4 + l / 32) (l % 32) a v 2 m 1646 1727 1734 ++ (copied k t.1 (4 + l / 32) a v 2 (m + 2) 1739 1745 ++ F))) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1735 (m + 2) 2 q1 (sB2 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 2 (m + 2) 1739 1745 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b20 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b21 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  have mid : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 112) 1644 m 2 q1 (sA2 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 2 m 1646 1727 1734 ++ (copied k t.1 (4 + l / 32) a v 2 (m + 2) 1739 1745 ++ F)) := fun q1 hp hr => by
    simp only [scaled, e1, e2, eq_self, show ¬(2 : Nat) = 0 by decide, show ¬(2 : Nat) = 3 by decide, ite_true, ite_false]
    refine Go.mono (n := n + 14 + 92) ?_ (by omega)
    exact sto_a2 h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by rw [← hC2]; exact tail q2 hp2 hr2
  intro q1 hp hr
  unfold scales
  by_cases h1 : field k 1304 1 = 0
  · rw [ite_eq_right (show ¬field k 1304 1 = 1 by omega)]
    exact (sto_c20 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)
  · rw [ite_eq_left (show field k 1304 1 = 1 by have := h.host.each.2; omega)]
    exact (sto_c21 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)

theorem quarter3 (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1865 (m + 4) 2 q1 (sEnd t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 121) 1746 m 2 q1 (sC3 t a v l p dn dc sl r u q1.col) (scales k v 3 m 1747 ++ (scaled k t.1 (4 + l / 32) (l % 32) a v 3 m 1757 1844 1851 ++ (copied k t.1 (4 + l / 32) a v 3 (m + 3) 1856 1864 ++ F))) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1852 (m + 3) 2 q1 (sB3 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 3 (m + 3) 1856 1864 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b30 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b31 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  have mid : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 112) 1755 m 2 q1 (sA3 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 3 m 1757 1844 1851 ++ (copied k t.1 (4 + l / 32) a v 3 (m + 3) 1856 1864 ++ F)) := fun q1 hp hr => by
    simp only [scaled, e1, e2, eq_self, show ¬(3 : Nat) = 0 by decide, ite_true, ite_false]
    refine Go.mono (n := n + 14 + 98) ?_ (by omega)
    exact sto_a3 h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by exact tail q2 hp2 hr2
  intro q1 hp hr
  unfold scales
  by_cases h1 : field k 1304 1 = 0
  · rw [ite_eq_right (show ¬field k 1304 1 = 1 by omega)]
    exact (sto_c30 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)
  · rw [ite_eq_left (show field k 1304 1 = 1 by have := h.host.each.2; omega)]
    exact (sto_c31 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)

/-- The scales. -/
theorem rowJoin (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1354 m 2 q1 (sRow t a v l p dn dc sl r u C) F) :
    Go k d t a (n + 120) 1232 m 2 q (sRead t a v l p dn dc sl r u C) (scaleRow k t.1 (4 + l / 32) (l % 32) a v m ++ F) := by
  have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega
  simp only [scaleRow, e1]
  by_cases h1 : field k 1288 1 = 0
  · rw [ite_eq_right (show ¬field k 1288 1 = 1 by omega)]
    exact (sto_row_one h hl h1 hR cont).mono (by omega)
  · have h1 : field k 1288 1 = 1 := by have := h.host.each.1; omega
    rw [ite_eq_left h1]
    by_cases hL : Low (ownRow k t.1 a v + l) (M k)
    · rw [ite_eq_left hL]; exact (sto_row_low h hl h1 hL hR cont).mono (by omega)
    · rw [ite_eq_right hL]; exact (sto_row_high h hl h1 hL hR cont).mono (by omega)
theorem colJoin (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31) (hu : ((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1420 (if field k 1304 1 = 1 then m + 1 else m) 2 q1 (sA0 t a v l p dn dc sl r u q1.col) F) :
    Go k d t a (n + 66) 1354 m 2 q (sRow t a v l p dn dc sl r u C) (scaleCol k t.1 (4 + l / 32) (l % 32) a v m ++ (⟨v + 1, 0, 1376, if field k 1304 1 = 1 then m + 1 else m, .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩ :: scales k v 0 (if field k 1304 1 = 1 then m + 1 else m) 1412 ++ F)) := by
  have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega
  simp only [scaleCol, scales, e1]
  by_cases h1 : field k 1304 1 = 0
  · have h2 : ¬field k 1304 1 = 1 := by omega
    simp only [h2, ite_false] at cont ⊢
    exact (sto_col_one h hl h1 hR hu cont).mono (by omega)
  · have h1 : field k 1304 1 = 1 := by have := h.host.each.2; omega
    rw [ite_eq_left h1] at cont
    simp only [h1, ite_true]
    by_cases hL : Low (ownRow k t.1 a v) (M k) ∧ Low2 l ((N k + (2 ^ 32 - (firstCol k t.1 a v))) % 2 ^ 32)
    · rw [ite_eq_left hL]; exact (sto_col_in h hl h1 hL hR hu cont).mono (by omega)
    · rw [ite_eq_right hL]; exact (sto_col_out h hl h1 hL hR hu cont).mono (by omega)
/-- The answer, and what it makes of the next square. -/
theorem readJoin (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ dn dc sl : Nat, (more (a v) = true → (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1)) → Go k d t a n 1232 m 2 q (sRead t a v l p dn dc sl r u C) F) :
    Go k d t a (n + 42) 1138 m 2 q (sHead t a v l p dn dc sl r u C) (reading v 0 m ![1143, 1146, 1155, 1156, 1160] ++ F) := by
  by_cases ht : turned k <;> by_cases hy : more (a v) = true
  · refine Go.mono (n := n + 42) (sto_read11 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_true], by simp only [across2, corner, ht, ite_true], rfl⟩
  · exact (sto_read10 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)
  · refine Go.mono (n := n + 27) (sto_read01 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_false], by simp only [across2, corner, ht, ite_false], rfl⟩
  · exact (sto_read00 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)

end
end Lachesis.GemmListener
