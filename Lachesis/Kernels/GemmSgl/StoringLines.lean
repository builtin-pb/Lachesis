import Kernels.GemmSgl.StoringBase

/-! # The storing warps, line by line: the way in

Written by `scripts/storing.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers before square `v`. -/
abbrev sHead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (v l p : Nat) : Regs :=
  [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (211, 1), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((p + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, (v % 4)), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, (v / 4 % 2)), (906, (v % 2)), (907, (v / 2 % 2))]

theorem sto_in (h : Setup k d) {l x8 x9 : Nat} (hl : l < 128)
    (cont : ∀ e1035, Go k d t a n 1080 (m + 1) 2 { q with ptr := e1035 } [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((e1035 + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, 0), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, 0), (906, 0), (907, 0)] F) :
    Go k d t a (n + 58) 346 m 2 q [(8, x8), (9, x9), (10, 262144), (11, (M k)), (12, (N k)), (14, (l + 128)), (16, ((l / 32) + 4)), (23, (rk k t.1)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (127, (l % 32)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, 1)] (⟨0, 0, 1034, m, .barSync 6 160, false⟩ :: ⟨0, 0, 1035, (m + 1), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [((l / 32) + 4), 1]) (w := 1) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.ne) 32 false) [((l / 32) + 4), 1] = 1) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 667) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 668) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [((l / 32) + 4), 0]) (w := 1) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.ne) 32 false) [((l / 32) + 4), 0] = 1) (by decide +kernel) hl) ?_
  refine Go.taken (pc := 766) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1030) (ns := [((l / 32) + 4), 4]) (w := 0) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.setp (.lt) 32 true) [((l / 32) + 4), 4] = 0) (by decide +kernel) hl) ?_
  refine Go.past (pc := 1031) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1032) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1033) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barSync (pc := 1034) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 1035) h rfl rfl rfl (by omega) ptrOpd fun e1035 =>  ?_
  refine Go.alu (pc := 1036) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1037) (ns := [x8]) (w := x8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1038) (ns := [x9]) (w := x9) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1039) (ns := [(l + 128), 127]) (w := l) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 127] = l) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1040) (ns := [(l + 128), 16]) (w := (65536 * l + 8388608)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 16] = (65536 * l + 8388608)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1041) (ns := [(65536 * l + 8388608), 6291456]) (w := (2097152 * (l / 32))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(65536 * l + 8388608), 6291456] = (2097152 * (l / 32))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1042) (ns := [(l + 128), 5]) (w := (32 * l + 4096)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 5] = (32 * l + 4096)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1043) (ns := [(32 * l + 4096), 192]) (w := (64 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(32 * l + 4096), 192] = (64 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1044) (ns := [(l + 128), 2]) (w := (2 * (l / 2 % 2))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 2] = (2 * (l / 2 % 2))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1045) (ns := [(l + 128), 4]) (w := (4 * (l / 4 % 2))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 4] = (4 * (l / 4 % 2))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1046) (ns := [(l + 128), 2]) (w := (4 * l + 512)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(l + 128), 2] = (4 * l + 512)) (by decide +kernel) hl) ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (14, (l + 128)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (127, (l % 32)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (863, e1035), (864, (adr (rk k t.1) 0)), (867, l), (869, (2097152 * (l / 32))), (870, (32 * l + 4096)), (871, (64 * (l / 2 % 4))), (872, (2 * (l / 2 % 2))), (873, (4 * (l / 4 % 2))), (874, (4 * l + 512))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1047) (ns := [(4 * l + 512), 24]) (w := (8 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(4 * l + 512), 24] = (8 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1048) (ns := [(64 * (l / 2 % 4)), (8 * (l / 2 % 4))]) (w := (72 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(64 * (l / 2 % 4)), (8 * (l / 2 % 4))] = (72 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1049) (ns := [(32 * l + 4096), 3872]) (w := (32 * (l % 2) + 256 * (l / 8))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(32 * l + 4096), 3872] = (32 * (l % 2) + 256 * (l / 8))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1050) (ns := [(32 * (l % 2) + 256 * (l / 8)), (72 * (l / 2 % 4))]) (w := (32 * l + 8 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(32 * (l % 2) + 256 * (l / 8)), (72 * (l / 2 % 4))] = (32 * l + 8 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1051) (ns := [(32 * l + 8 * (l / 2 % 4)), 1]) (w := (64 * l + 16 * (l / 2 % 4))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(32 * l + 8 * (l / 2 % 4)), 1] = (64 * l + 16 * (l / 2 % 4))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1052) (ns := [(adr (rk k t.1) 0), (64 * l + 16 * (l / 2 % 4))]) (w := (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1053) (ns := [(l + 128), 96]) (w := (32 * (l / 32))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(l + 128), 96] = (32 * (l / 32))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1054) (ns := [(l % 32), (32 * (l / 32))]) (w := l) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.or 32) [(l % 32), (32 * (l / 32))] = l) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1055) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1056) (ns := [l]) (w := l) h rfl rfl rfl rfl rfl ((a_cvt ..).trans (by omega)) ?_
  refine Go.alu (pc := 1057) (ns := [e1035, (2097152 * (l / 32))]) (w := (((e1035 + l / 32 * 2097152) % 4294967296))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1058) (ns := [(2 * (l / 2 % 2))]) (w := (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.neg 32) [(2 * (l / 2 % 2))] = (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1059) (ns := [2, (4 * (l / 4 % 2))]) (w := (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.sub 32) [2, (4 * (l / 4 % 2))] = (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1060) (ns := [(4 * (l / 4 % 2))]) (w := (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.neg 32) [(4 * (l / 4 % 2))] = (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1061) (ns := [(4 * l + 512), 508]) (w := (4 * l)) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.and 32) [(4 * l + 512), 508] = (4 * l)) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1062) (ns := [(adr (rk k t.1) 0), (4 * l)]) (w := (adr (rk k t.1) (4 * l))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1063) (ns := [262144, 0]) (w := 262144) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1064) (ns := [262144, 16777216]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1065) (ns := [262144, 4398046511104]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1066) (ns := [4398046773248, 18446744073709551615, 1]) (w := 4398046773248) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1067) (ns := [4398046773248, 1664]) (w := 4398046774912) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1068) (ns := [(Arr.weightScale.addr k)]) (w := (Arr.weightScale.addr k)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1069) (ns := [(Arr.tokenScale.addr k)]) (w := (Arr.tokenScale.addr k)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1070) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((e1035 + l / 32 * 2097152) % 4294967296))), (886, (((4294967296 - 2 * (l / 2 % 2)) % 4294967296))), (887, (((4294967298 - 4 * (l / 4 % 2)) % 4294967296))), (888, (((4294967296 - 4 * (l / 4 % 2)) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1071) (ns := [(((4294967296 - 2 * (l / 2 % 2)) % 4294967296)), 4]) (w := (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967296 - 2 * (l / 2 % 2)) % 4294967296)), 4] = (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1072) (ns := [(adr (rk k t.1) (64 * l + 16 * (l / 2 % 4))), (((4294967296 - 32 * (l / 2 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))) h rfl rfl rfl rfl rfl (sBack (y := 32 * (l / 2 % 2)) (by omega) (by omega) rfl (by omega)) ?_
  refine Go.alu (pc := 1073) (ns := [(((4294967296 - 4 * (l / 4 % 2)) % 4294967296)), 4]) (w := (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967296 - 4 * (l / 4 % 2)) % 4294967296)), 4] = (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1074) (ns := [(adr (rk k t.1) (64 * l + 16 * (l / 2 % 4))), (((4294967296 - 64 * (l / 4 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))) h rfl rfl rfl rfl rfl (sBack (y := 64 * (l / 4 % 2)) (by omega) (by omega) rfl (by omega)) ?_
  refine Go.alu (pc := 1075) (ns := [(((4294967298 - 4 * (l / 4 % 2)) % 4294967296)), 4]) (w := (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply (.shl 32) [(((4294967298 - 4 * (l / 4 % 2)) % 4294967296)), 4] = (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))) (by decide +kernel) hl) ?_
  refine Go.alu (pc := 1076) (ns := [(adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2)))), (((4294967328 - 64 * (l / 4 % 2)) % 4294967296))]) (w := (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))) h rfl rfl rfl rfl rfl (sWrap (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1077) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1078) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(10, 262144), (11, (M k)), (12, (N k)), (26, (Arr.tokenScale.addr k)), (27, (field k 1288 4)), (28, (Arr.weightScale.addr k)), (29, (field k 1304 4)), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (880, (adr (rk k t.1) (64 * l + 16 * (l / 2 % 4)))), (881, (32 * (l / 32))), (883, l), (884, l), (885, (((e1035 + l / 32 * 2097152) % 4294967296))), (890, (adr (rk k t.1) (4 * l))), (895, 4398046774912), (896, (Arr.weightScale.addr k)), (897, (Arr.tokenScale.addr k)), (898, 0), (900, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))))), (902, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))))), (904, (adr (rk k t.1) ((64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))))), (905, 0), (906, 0), (907, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e1035

end
end Lachesis.GemmSgl
