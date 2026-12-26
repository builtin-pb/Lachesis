import Kernels.Gemm.StoringBase

/-! # The storing warps, line by line: the way in

Written by `scripts/storing.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem sto_in (h : Setup k d) {l x8 x9 : Nat} (hl : l < 128) 
    (cont : ∀ e1096, Go k d t a n 1139 (m + 1) 2 { q with ptr := e1096 } [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 (fun _ => 0) 0)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((e1096 + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, 0), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, 0), (958, 0), (959, 0)] F) :
    Go k d t a (n + 56) 381 m 2 q [(8, x8), (9, x9), (10, 262144), (11, (M k)), (12, (N k)), (14, (l + 128)), (16, ((l / 32) + 4)), (23, (rk k t.1)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (132, (l % 32)), (193, (down2 k t.1 (fun _ => 0) 0)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (318, 1)] (⟨0, 0, 1095, m, .barSync 6 160, false⟩ :: ⟨0, 0, 1096, (m + 1), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega
  refine Go.taken (pc := 381) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [((l / 32) + 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.ne) 32 false) [((l / 32) + 4), 1] = 1) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 727) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 728) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 729) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 825) (ns := [((l / 32) + 4), 0]) (w := 1) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.ne) 32 false) [((l / 32) + 4), 0] = 1) (by decide +kernel) hl) ?_
  refine Go.taken (pc := 826) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1091) (ns := [((l / 32) + 4), 4]) (w := 0) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.lt) 32 true) [((l / 32) + 4), 4] = 0) (by decide +kernel) hl) ?_
  refine Go.past (pc := 1092) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1093) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1094) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1095) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 1096) h rfl rfl rfl (by omega) ptrOpd fun e1096 =>  ?_
  refine Go.alu (pc := 1097) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1098) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1099) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1100) (ns := [(l + 128), 127]) (w := l) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 127] = l) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1101) (ns := [(l + 128), 16]) (w := (65536 * l + 8388608)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 16] = (65536 * l + 8388608)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1102) (ns := [(65536 * l + 8388608), 6291456]) (w := (2097152 * (l / 32))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(65536 * l + 8388608), 6291456] = (2097152 * (l / 32))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1103) (ns := [(l + 128), 5]) (w := (32 * l + 4096)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 5] = (32 * l + 4096)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1104) (ns := [(32 * l + 4096), 192]) (w := (64 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(32 * l + 4096), 192] = (64 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1105) (ns := [(l + 128), 2]) (w := (2 * (l / 2 % 2))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 2] = (2 * (l / 2 % 2))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1106) (ns := [(l + 128), 4]) (w := (4 * (l / 4 % 2))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 4] = (4 * (l / 4 % 2))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1107) (ns := [(l + 128), 2]) (w := (4 * l + 512)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 2] = (4 * l + 512)) (by decide +kernel) hl) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (14, (l + 128)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (132, (l % 32)), (193, (down2 k t.1 (fun _ => 0) 0)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (917, e1096), (918, (adr (rk k t.1) 0)), (921, l), (923, (2097152 * (l / 32))), (924, (32 * l + 4096)), (925, (64 * (l / 2 % 4))), (926, (2 * (l / 2 % 2))), (927, (4 * (l / 4 % 2))), (928, (4 * l + 512))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1108) (ns := [(4 * l + 512), 24]) (w := (8 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(4 * l + 512), 24] = (8 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1109) (ns := [(64 * (l / 2 % 4)), (8 * (l / 2 % 4))]) (w := (72 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(64 * (l / 2 % 4)), (8 * (l / 2 % 4))] = (72 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1110) (ns := [(32 * l + 4096), 3872]) (w := (32 * (l % 2) + 256 * (l / 8))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(32 * l + 4096), 3872] = (32 * (l % 2) + 256 * (l / 8))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1111) (ns := [(32 * (l % 2) + 256 * (l / 8)), (72 * (l / 2 % 4))]) (w := (32 * l + 8 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(32 * (l % 2) + 256 * (l / 8)), (72 * (l / 2 % 4))] = (32 * l + 8 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1112) (ns := [(32 * l + 8 * (l / 2 % 4)), 1]) (w := (64 * l + 16 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(32 * l + 8 * (l / 2 % 4)), 1] = (64 * l + 16 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1113) (ns := [(adr (rk k t.1) 0), (64 * l + 16 * (l / 2 % 4))]) (w := (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1114) (ns := [(l + 128), 96]) (w := (32 * (l / 32))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 96] = (32 * (l / 32))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1115) (ns := [(l % 32), (32 * (l / 32))]) (w := l) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(l % 32), (32 * (l / 32))] = l) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1116) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1117) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1118) (ns := [e1096, (2097152 * (l / 32))]) (w := (((e1096 + l / 32 * 2097152) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1119) (ns := [(2 * (l / 2 % 2))]) (w := (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.neg 32) [(2 * (l / 2 % 2))] = (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1120) (ns := [2, (4 * (l / 4 % 2))]) (w := (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.sub 32) [2, (4 * (l / 4 % 2))] = (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1121) (ns := [(4 * (l / 4 % 2))]) (w := (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.neg 32) [(4 * (l / 4 % 2))] = (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1122) (ns := [(4 * l + 512), 508]) (w := (4 * l)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(4 * l + 512), 508] = (4 * l)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1123) (ns := [(adr (rk k t.1) 0), (4 * l)]) (w := (adr (rk k t.1) (4 * l))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1124) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1125) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1126) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1127) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1128) (ns := [4398046773248, 1664]) (w := 4398046774912) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1129) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1130) (ns := [(((4294967296 - 2 * (l / 2 % 2)) % 4294967296)), 4]) (w := (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967296 - 2 * (l / 2 % 2)) % 4294967296)), 4] = (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1131) (ns := [(adr (rk k t.1) (64 * l + 16 * (l / 2 % 4))), (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))) h rfl rfl rfl rfl rfl (sBack (y := 32 * (l / 2 % 2)) (by omega) (by omega) rfl (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 (fun _ => 0) 0)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((e1096 + l / 32 * 2097152) % 4294967296))), (941, (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))), (942, (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, 0), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2)))))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1132) (ns := [(((4294967296 - 4 * (l / 4 % 2)) % 4294967296)), 4]) (w := (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967296 - 4 * (l / 4 % 2)) % 4294967296)), 4] = (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1133) (ns := [(adr (rk k t.1) (64 * l + 16 * (l / 2 % 4))), (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))) h rfl rfl rfl rfl rfl (sBack (y := 64 * (l / 4 % 2)) (by omega) (by omega) rfl (by omega)) ?_
  refine Go.alu (pc := 1134) (ns := [(((4294967298 - 4 * (l / 4 % 2)) % 4294967296)), 4]) (w := (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967298 - 4 * (l / 4 % 2)) % 4294967296)), 4] = (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1135) (ns := [(adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2)))), (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))) h rfl rfl rfl rfl rfl (sWrap (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1136) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1137) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1138) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (193, (down2 k t.1 (fun _ => 0) 0)), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 (fun _ => 0) 0)), (241, 0), (242, 0), (300, (field k 1968 4)), (934, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (937, l), (938, l), (939, (((e1096 + l / 32 * 2097152) % 4294967296))), (944, (adr (rk k t.1) (4 * l))), (949, 4398046774912), (950, 0), (952, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (954, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (956, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (957, 0), (958, 0), (959, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e1096

end
end Lachesis.Gemm
