import Kernels.GemmListener.StoringBase

/-! # The storing warps, line by line: the way in

Written by `scripts/storing.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem sto_in (h : Setup k d) {l x8 x9 : Nat} (hl : l < 128) 
    (cont : ∀ e1050, Go k d t a n 1093 (m + 1) 2 { q with ptr := e1050 } [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((e1050 + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, 0), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, 0), (919, 0), (920, 0)] F) :
    Go k d t a (n + 56) 360 m 2 q [(8, x8), (9, x9), (10, 262144), (11, (M k)), (12, (N k)), (14, (l + 128)), (16, ((l / 32) + 4)), (23, (rk k t.1)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (130, (l % 32)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (296, 1)] (⟨0, 0, 1049, m, .barSync 6 160, false⟩ :: ⟨0, 0, 1050, (m + 1), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [((l / 32) + 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.ne) 32 false) [((l / 32) + 4), 1] = 1) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 688) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 689) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [((l / 32) + 4), 0]) (w := 1) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.ne) 32 false) [((l / 32) + 4), 0] = 1) (by decide +kernel) hl) ?_
  refine Go.taken (pc := 787) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1045) (ns := [((l / 32) + 4), 4]) (w := 0) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.lt) 32 true) [((l / 32) + 4), 4] = 0) (by decide +kernel) hl) ?_
  refine Go.past (pc := 1046) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1047) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1048) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1049) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 1050) h rfl rfl rfl (by omega) ptrOpd fun e1050 =>  ?_
  refine Go.alu (pc := 1051) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1052) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1053) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1054) (ns := [(l + 128), 127]) (w := l) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 127] = l) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1055) (ns := [(l + 128), 16]) (w := (65536 * l + 8388608)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 16] = (65536 * l + 8388608)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1056) (ns := [(65536 * l + 8388608), 6291456]) (w := (2097152 * (l / 32))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(65536 * l + 8388608), 6291456] = (2097152 * (l / 32))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1057) (ns := [(l + 128), 5]) (w := (32 * l + 4096)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 5] = (32 * l + 4096)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1058) (ns := [(32 * l + 4096), 192]) (w := (64 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(32 * l + 4096), 192] = (64 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1059) (ns := [(l + 128), 2]) (w := (2 * (l / 2 % 2))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 2] = (2 * (l / 2 % 2))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1060) (ns := [(l + 128), 4]) (w := (4 * (l / 4 % 2))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 4] = (4 * (l / 4 % 2))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1061) (ns := [(l + 128), 2]) (w := (4 * l + 512)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 2] = (4 * l + 512)) (by decide +kernel) hl) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (14, (l + 128)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (130, (l % 32)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (878, e1050), (879, (adr (rk k t.1) 0)), (882, l), (884, (2097152 * (l / 32))), (885, (32 * l + 4096)), (886, (64 * (l / 2 % 4))), (887, (2 * (l / 2 % 2))), (888, (4 * (l / 4 % 2))), (889, (4 * l + 512))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1062) (ns := [(4 * l + 512), 24]) (w := (8 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(4 * l + 512), 24] = (8 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1063) (ns := [(64 * (l / 2 % 4)), (8 * (l / 2 % 4))]) (w := (72 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(64 * (l / 2 % 4)), (8 * (l / 2 % 4))] = (72 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1064) (ns := [(32 * l + 4096), 3872]) (w := (32 * (l % 2) + 256 * (l / 8))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(32 * l + 4096), 3872] = (32 * (l % 2) + 256 * (l / 8))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1065) (ns := [(32 * (l % 2) + 256 * (l / 8)), (72 * (l / 2 % 4))]) (w := (32 * l + 8 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(32 * (l % 2) + 256 * (l / 8)), (72 * (l / 2 % 4))] = (32 * l + 8 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1066) (ns := [(32 * l + 8 * (l / 2 % 4)), 1]) (w := (64 * l + 16 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(32 * l + 8 * (l / 2 % 4)), 1] = (64 * l + 16 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1067) (ns := [(adr (rk k t.1) 0), (64 * l + 16 * (l / 2 % 4))]) (w := (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1068) (ns := [(l + 128), 96]) (w := (32 * (l / 32))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 96] = (32 * (l / 32))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1069) (ns := [(l % 32), (32 * (l / 32))]) (w := l) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(l % 32), (32 * (l / 32))] = l) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1070) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1071) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1072) (ns := [e1050, (2097152 * (l / 32))]) (w := (((e1050 + l / 32 * 2097152) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1073) (ns := [(2 * (l / 2 % 2))]) (w := (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.neg 32) [(2 * (l / 2 % 2))] = (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1074) (ns := [2, (4 * (l / 4 % 2))]) (w := (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.sub 32) [2, (4 * (l / 4 % 2))] = (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1075) (ns := [(4 * (l / 4 % 2))]) (w := (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.neg 32) [(4 * (l / 4 % 2))] = (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1076) (ns := [(4 * l + 512), 508]) (w := (4 * l)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(4 * l + 512), 508] = (4 * l)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1077) (ns := [(adr (rk k t.1) 0), (4 * l)]) (w := (adr (rk k t.1) (4 * l))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1078) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1080) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1081) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1082) (ns := [4398046773248, 1664]) (w := 4398046774912) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1083) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1084) (ns := [(((4294967296 - 2 * (l / 2 % 2)) % 4294967296)), 4]) (w := (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967296 - 2 * (l / 2 % 2)) % 4294967296)), 4] = (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1085) (ns := [(adr (rk k t.1) (64 * l + 16 * (l / 2 % 4))), (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))) h rfl rfl rfl rfl rfl (sBack (y := 32 * (l / 2 % 2)) (by omega) (by omega) rfl (by omega)) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((e1050 + l / 32 * 2097152) % 4294967296))), (902, (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))), (903, (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, 0), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2)))))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1086) (ns := [(((4294967296 - 4 * (l / 4 % 2)) % 4294967296)), 4]) (w := (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967296 - 4 * (l / 4 % 2)) % 4294967296)), 4] = (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1087) (ns := [(adr (rk k t.1) (64 * l + 16 * (l / 2 % 4))), (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))) h rfl rfl rfl rfl rfl (sBack (y := 64 * (l / 4 % 2)) (by omega) (by omega) rfl (by omega)) ?_
  refine Go.alu (pc := 1088) (ns := [(((4294967298 - 4 * (l / 4 % 2)) % 4294967296)), 4]) (w := (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967298 - 4 * (l / 4 % 2)) % 4294967296)), 4] = (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1089) (ns := [(adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2)))), (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))) h rfl rfl rfl rfl rfl (sWrap (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1090) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1091) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1092) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (27, (Arr.tokenScale.addr k)), (28, (field k 1288 1)), (30, (Arr.weightScale.addr k)), (31, (field k 1304 1)), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 (fun _ => 0) 0)), (218, 0), (219, 0), (221, (down2 k t.1 (fun _ => 0) 0)), (278, (field k 1968 4)), (895, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (898, l), (899, l), (900, (((e1050 + l / 32 * 2097152) % 4294967296))), (905, (adr (rk k t.1) (4 * l))), (910, 4398046774912), (911, 0), (913, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (915, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (917, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (918, 0), (919, 0), (920, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e1050

end
end Lachesis.GemmListener
