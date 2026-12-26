import Kernels.Gemm.StoringScales
import Kernels.Gemm.StoringLines
import Kernels.Gemm.Storing0
import Kernels.Gemm.Storing1
import Kernels.Gemm.Storing2
import Kernels.Gemm.Storing3

/-! # The storing warps: the parts of a square joined

Written by `scripts/storing.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

variable {C : Nat → Nat}

abbrev sHead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2))]

abbrev sRead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 a v)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (958, (v % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl)]

abbrev sRow {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1063, u), (1064, r)]

abbrev sA0 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0))]

abbrev sB0 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1150, (ind (31 < l))), (1153, (adr (rk k t.1) (8 * (v % 4))))]

abbrev sC1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4)))), (1273, (ind (field k 1304 1 = 0)))]

abbrev sA1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4))))]

abbrev sB1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4)))), (1276, (ind (31 < l)))]

abbrev sC2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4)))), (1395, (ind (field k 1304 1 = 0)))]

abbrev sA2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4))))]

abbrev sB2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4)))), (1398, (ind (31 < l)))]

abbrev sC3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4)))), (1517, (ind (field k 1304 1 = 0)))]

abbrev sA3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, (v % 4)), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1064, r), (1106, (C 31)), (1117, (((p + l / 32 * 2097152 + 128 * (v % 4)) % 4294967296))), (1118, (C 30)), (1119, (C 29)), (1120, (C 28)), (1121, (C 27)), (1122, (C 26)), (1123, (C 25)), (1124, (C 24)), (1125, (C 23)), (1126, (C 22)), (1127, (C 21)), (1128, (C 20)), (1129, (C 19)), (1130, (C 18)), (1131, (C 17)), (1132, (C 16)), (1133, (C 15)), (1134, (C 14)), (1135, (C 13)), (1136, (C 12)), (1137, (C 11)), (1138, (C 10)), (1139, (C 9)), (1140, (C 8)), (1141, (C 7)), (1142, (C 6)), (1143, (C 5)), (1144, (C 4)), (1145, (C 3)), (1146, (C 2)), (1147, (C 1)), (1148, (C 0)), (1149, l), (1153, (adr (rk k t.1) (8 * (v % 4))))]

abbrev sB3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (970, (ind (more (a v) = true))), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1053, (ownRow k t.1 a v)), (1054, (firstCol k t.1 a v)), (1520, (ind (31 < l))), (1557, ((v % 4) + 1))]

abbrev sEnd {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((p + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, (v / 4 % 2)), (959, (v / 2 % 2)), (971, dn), (972, dc), (973, sl), (1052, ((v % 2) + 1)), (1557, ((v % 4) + 1)), (1643, (ind (v % 4 = 3))), (1644, (ind (v % 2 = 1))), (1645, (ind (more (a v) = true)))]

theorem quarter0 (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1523 (m + 3) 2 q1 (sC1 t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 113) 1415 m 2 q1 (sA0 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 0 m 1424 1505 1512 ++ (copied k t.1 (4 + l / 32) a v 0 (m + 2) 1516 1522 ++ F)) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1513 (m + 2) 2 q1 (sB0 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 0 (m + 2) 1516 1522 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b00 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b01 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  exact fun q1 hp hr => by
    simp only [scaled, e1, e2, eq_self, show ¬(0 : Nat) = 3 by decide, ite_true, ite_false]
    refine Go.mono (n := n + 14 + 99) ?_ (by omega)
    exact sto_a0 h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by rw [← hC2]; exact tail q2 hp2 hr2

theorem quarter1 (h : Setup k d) {v l p dn dc sl r u : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → (firstCol k t.1 a v) < 2 ^ 31 ∧ (ownRow k t.1 a v) < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1634 (m + 3) 2 q1 (sC2 t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 121) 1523 m 2 q1 (sC1 t a v l p dn dc sl r u q1.col) (scales k v 1 m 1524 ++ (scaled k t.1 (4 + l / 32) (l % 32) a v 1 m 1534 1615 1622 ++ (copied k t.1 (4 + l / 32) a v 1 (m + 2) 1627 1633 ++ F))) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1623 (m + 2) 2 q1 (sB1 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 1 (m + 2) 1627 1633 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b10 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b11 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  have mid : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 112) 1532 m 2 q1 (sA1 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 1 m 1534 1615 1622 ++ (copied k t.1 (4 + l / 32) a v 1 (m + 2) 1627 1633 ++ F)) := fun q1 hp hr => by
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
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1745 (m + 3) 2 q1 (sC3 t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 121) 1634 m 2 q1 (sC2 t a v l p dn dc sl r u q1.col) (scales k v 2 m 1635 ++ (scaled k t.1 (4 + l / 32) (l % 32) a v 2 m 1645 1726 1733 ++ (copied k t.1 (4 + l / 32) a v 2 (m + 2) 1738 1744 ++ F))) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1734 (m + 2) 2 q1 (sB2 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 2 (m + 2) 1738 1744 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b20 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b21 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  have mid : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 112) 1643 m 2 q1 (sA2 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 2 m 1645 1726 1733 ++ (copied k t.1 (4 + l / 32) a v 2 (m + 2) 1738 1744 ++ F)) := fun q1 hp hr => by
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
    (cont : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a n 1864 (m + 4) 2 q1 (sEnd t a v l p dn dc sl r u q1.col) F) : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) →
      Go k d t a (n + 121) 1745 m 2 q1 (sC3 t a v l p dn dc sl r u q1.col) (scales k v 3 m 1746 ++ (scaled k t.1 (4 + l / 32) (l % 32) a v 3 m 1756 1843 1850 ++ (copied k t.1 (4 + l / 32) a v 3 (m + 3) 1855 1863 ++ F))) := by
  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 14) 1851 (m + 3) 2 q1 (sB3 t a v l p dn dc sl r u q1.col) (copied k t.1 (4 + l / 32) a v 3 (m + 3) 1855 1863 ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b30 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b31 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
  have mid : ∀ q1 : St, q1.ptr = p → (isRow k t.1 a v l = true → r = q1.row) → Go k d t a (n + 112) 1754 m 2 q1 (sA3 t a v l p dn dc sl r u q1.col) (scaled k t.1 (4 + l / 32) (l % 32) a v 3 m 1756 1843 1850 ++ (copied k t.1 (4 + l / 32) a v 3 (m + 3) 1855 1863 ++ F)) := fun q1 hp hr => by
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
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (((firstCol k t.1 a v) < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ((firstCol k t.1 a v) + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1355 m 2 q1 (sRow t a v l p dn dc sl r u C) F) :
    Go k d t a (n + 120) 1233 m 2 q (sRead t a v l p dn dc sl r u C) (scaleRow k t.1 (4 + l / 32) (l % 32) a v m ++ F) := by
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
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1415 (if field k 1304 1 = 1 then m + 1 else m) 2 q1 (sA0 t a v l p dn dc sl r u q1.col) F) :
    Go k d t a (n + 59) 1355 m 2 q (sRow t a v l p dn dc sl r u C) (scaleCol k t.1 (4 + l / 32) (l % 32) a v m ++ (scales k v 0 (if field k 1304 1 = 1 then m + 1 else m) 1407 ++ F)) := by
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
    (cont : ∀ dn dc sl : Nat, (more (a v) = true → (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1)) → Go k d t a n 1233 m 2 q (sRead t a v l p dn dc sl r u C) F) :
    Go k d t a (n + 42) 1139 m 2 q (sHead t a v l p dn dc sl r u C) (reading v 0 m ![1144, 1147, 1156, 1157, 1161] ++ F) := by
  by_cases ht : turned k <;> by_cases hy : more (a v) = true
  · refine Go.mono (n := n + 42) (sto_read11 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_true], by simp only [across2, corner, ht, ite_true], rfl⟩
  · exact (sto_read10 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)
  · refine Go.mono (n := n + 27) (sto_read01 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_false], by simp only [across2, corner, ht, ite_false], rfl⟩
  · exact (sto_read00 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)

end
end Lachesis.Gemm
