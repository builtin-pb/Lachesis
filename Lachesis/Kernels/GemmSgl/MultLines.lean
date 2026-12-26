import Kernels.GemmSgl.MultBase

/-! # The multiplying warp, line by line

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem mul_in0 (h : Setup k d) (hr : rk k t.1 = 0)
    (cont : ∀ e775 : Nat, Go k d t a n 809 (m + 3) 2 { q with ptr := e775 } [(13, (K k)), (24, 0), (25, 1), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)] F) :
    Go k d t a (n + 49) 346 m 2 q [(13, (K k)), (16, 0), (24, 0), (25, 1), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (23, 0), (283, 1)] (⟨0, 0, 770, m, .alloc, false⟩ :: ⟨0, 0, 771, (m + 1), .wbar, false⟩ :: ⟨0, 0, 774, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 775, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 766) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 767) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 768) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 769) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 770) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 771) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 772) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 774) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 775) h rfl rfl rfl (by omega) ptrOpd fun e775 =>  ?_
  refine Go.alu (pc := 776) (ns := [(adr (rk k t.1) 0), 17408]) (w := (adr (rk k t.1) 17408)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [(adr (rk k t.1) 17408), 4]) (w := (((rk k t.1) * 2 ^ 20 + 1152))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [(((rk k t.1) * 2 ^ 20 + 1152)), 16320]) (w := 1152) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 779) (ns := [1152]) (w := 1152) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [1152, 4611756662049538048]) (w := 4611756662049539200) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [(adr (rk k t.1) 0), 148480]) (w := (adr (rk k t.1) 148480)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) 148480), 4]) (w := (((rk k t.1) * 2 ^ 20 + 9344))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(((rk k t.1) * 2 ^ 20 + 9344)), 16320]) (w := 9344) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (16, 0), (24, 0), (25, 1), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (643, e775), (648, 4611756662049539200), (651, 9344)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 784) (ns := [9344]) (w := 9344) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [9344, 4611756662049538048]) (w := 4611756662049547392) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 787) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 788) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 791) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.unpack (pc := 792) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 794) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 795) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 796) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [3, 0]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [3, 0, 1]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 808) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e775

theorem mul_in1 (h : Setup k d) (hr : rk k t.1 = 1)
    (cont : ∀ e775 : Nat, Go k d t a n 809 (m + 3) 2 { q with ptr := e775 } [(13, (K k)), (24, 1), (25, 0), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)] F) :
    Go k d t a (n + 49) 346 m 2 q [(13, (K k)), (16, 0), (24, 1), (25, 0), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (23, 1), (283, 1)] (⟨0, 0, 770, m, .alloc, false⟩ :: ⟨0, 0, 771, (m + 1), .wbar, false⟩ :: ⟨0, 0, 774, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 775, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 766) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 767) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 768) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 769) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 770) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 771) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 772) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 774) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 775) h rfl rfl rfl (by omega) ptrOpd fun e775 =>  ?_
  refine Go.alu (pc := 776) (ns := [(adr (rk k t.1) 0), 17408]) (w := (adr (rk k t.1) 17408)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [(adr (rk k t.1) 17408), 4]) (w := (((rk k t.1) * 2 ^ 20 + 1152))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [(((rk k t.1) * 2 ^ 20 + 1152)), 16320]) (w := 1152) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 779) (ns := [1152]) (w := 1152) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [1152, 4611756662049538048]) (w := 4611756662049539200) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [(adr (rk k t.1) 0), 148480]) (w := (adr (rk k t.1) 148480)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) 148480), 4]) (w := (((rk k t.1) * 2 ^ 20 + 9344))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(((rk k t.1) * 2 ^ 20 + 9344)), 16320]) (w := 9344) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (16, 0), (24, 1), (25, 0), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (643, e775), (648, 4611756662049539200), (651, 9344)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 784) (ns := [9344]) (w := 9344) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [9344, 4611756662049538048]) (w := 4611756662049547392) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 787) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 788) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 791) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.unpack (pc := 792) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 794) (ns := [(cy k t.1 % 2), 1]) (w := 0) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 795) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 796) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [3, 0]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [3, 0, 1]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 808) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e775

theorem mul_in2 (h : Setup k d) (hr : rk k t.1 = 2)
    (cont : ∀ e775 : Nat, Go k d t a n 809 (m + 3) 2 { q with ptr := e775 } [(13, (K k)), (24, 0), (25, 3), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)] F) :
    Go k d t a (n + 49) 346 m 2 q [(13, (K k)), (16, 0), (24, 0), (25, 3), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (23, 2), (283, 1)] (⟨0, 0, 770, m, .alloc, false⟩ :: ⟨0, 0, 771, (m + 1), .wbar, false⟩ :: ⟨0, 0, 774, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 775, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [2, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 766) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 767) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 768) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 769) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 770) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 771) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 772) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 774) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 775) h rfl rfl rfl (by omega) ptrOpd fun e775 =>  ?_
  refine Go.alu (pc := 776) (ns := [(adr (rk k t.1) 0), 17408]) (w := (adr (rk k t.1) 17408)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [(adr (rk k t.1) 17408), 4]) (w := (((rk k t.1) * 2 ^ 20 + 1152))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [(((rk k t.1) * 2 ^ 20 + 1152)), 16320]) (w := 1152) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 779) (ns := [1152]) (w := 1152) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [1152, 4611756662049538048]) (w := 4611756662049539200) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [(adr (rk k t.1) 0), 148480]) (w := (adr (rk k t.1) 148480)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) 148480), 4]) (w := (((rk k t.1) * 2 ^ 20 + 9344))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(((rk k t.1) * 2 ^ 20 + 9344)), 16320]) (w := 9344) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (16, 0), (24, 0), (25, 3), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (643, e775), (648, 4611756662049539200), (651, 9344)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 784) (ns := [9344]) (w := 9344) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [9344, 4611756662049538048]) (w := 4611756662049547392) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 787) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 788) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 791) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.unpack (pc := 792) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 794) (ns := [(cy k t.1 % 2), 1]) (w := 2) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 795) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 796) (ns := [2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [3, 2]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [12]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [12, 0, 1]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 808) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e775

theorem mul_in3 (h : Setup k d) (hr : rk k t.1 = 3)
    (cont : ∀ e775 : Nat, Go k d t a n 809 (m + 3) 2 { q with ptr := e775 } [(13, (K k)), (24, 1), (25, 2), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)] F) :
    Go k d t a (n + 49) 346 m 2 q [(13, (K k)), (16, 0), (24, 1), (25, 2), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (23, 3), (283, 1)] (⟨0, 0, 770, m, .alloc, false⟩ :: ⟨0, 0, 771, (m + 1), .wbar, false⟩ :: ⟨0, 0, 774, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 775, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  have hpl := (h.place t.1.isLt).2.2.2
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 668) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 766) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 767) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 768) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 769) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 770) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 771) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 772) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 773) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 774) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 775) h rfl rfl rfl (by omega) ptrOpd fun e775 =>  ?_
  refine Go.alu (pc := 776) (ns := [(adr (rk k t.1) 0), 17408]) (w := (adr (rk k t.1) 17408)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 777) (ns := [(adr (rk k t.1) 17408), 4]) (w := (((rk k t.1) * 2 ^ 20 + 1152))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 778) (ns := [(((rk k t.1) * 2 ^ 20 + 1152)), 16320]) (w := 1152) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 779) (ns := [1152]) (w := 1152) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 780) (ns := [1152, 4611756662049538048]) (w := 4611756662049539200) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 781) (ns := [(adr (rk k t.1) 0), 148480]) (w := (adr (rk k t.1) 148480)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 782) (ns := [(adr (rk k t.1) 148480), 4]) (w := (((rk k t.1) * 2 ^ 20 + 9344))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 783) (ns := [(((rk k t.1) * 2 ^ 20 + 9344)), 16320]) (w := 9344) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (16, 0), (24, 1), (25, 2), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (195, 15), (643, e775), (648, 4611756662049539200), (651, 9344)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 784) (ns := [9344]) (w := 9344) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 785) (ns := [9344, 4611756662049538048]) (w := 4611756662049547392) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 786) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 787) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 788) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 789) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 791) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.unpack (pc := 792) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 793) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 794) (ns := [(cy k t.1 % 2), 1]) (w := 2) h rfl rfl rfl rfl rfl (shlLit (P := 2) (by decide) (by omega)) ?_
  refine Go.alu (pc := 795) (ns := [(cx k t.1 % 2), 4294967294]) (w := 0) h rfl rfl rfl rfl rfl (bitOff (by omega)) ?_
  refine Go.alu (pc := 796) (ns := [2, 0]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 797) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 798) (ns := [3, 2]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 799) (ns := [12]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 800) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [12, 0, 1]) (w := 12) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 803) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 804) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 805) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 808) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (195, 15), (643, e775), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, 1), (673, 0), (674, 0), (675, 0), (676, 0), (677, 0), (678, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e775

theorem mul_read11 (h : Setup k d) {x25 x195 x648 x653 x659 x661 x671 x673 x677 : Nat} {v y : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 849 m 2 q [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1)), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32)), (709, 0), (710, x673)] F) :
    Go k d t a (n + 40) 809 m 2 q [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32))] (⟨(v + 1), 0, 815, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 818, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 827, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 828, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 832, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 843, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 809) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 812) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 813) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 814) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 815) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 818) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 819) h rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 821) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 822) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 823) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 824) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 825) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 826) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 827) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 828) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 831) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 832) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v697 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 833) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 834) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 835) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 836) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 837) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 839) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 840) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 841) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 843) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 844) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 845) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 847) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [x673]) (w := x673) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1)), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32)), (709, 0), (710, x673)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read10 (h : Setup k d) {x13 x25 x195 x643 x648 x653 x659 x661 x663 x671 x672 x673 x674 x677 x678 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 964 m 2 q [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, 1), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 809 m 2 q [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, x678)] (⟨(v + 1), 0, 815, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 818, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 827, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 828, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 832, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 809) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 812) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 813) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 814) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 815) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 818) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 819) h rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 821) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 822) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 823) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 824) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 825) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 826) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 827) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 828) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 831) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 832) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v697 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, 1), (690, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 833) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 834) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, 1), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read01 (h : Setup k d) {x25 x195 x648 x653 x659 x661 x671 x673 x677 : Nat} {v y : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 849 m 2 q [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1)), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32)), (709, 0), (710, x673)] F) :
    Go k d t a (n + 40) 809 m 2 q [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32))] (⟨(v + 1), 0, 815, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 818, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 827, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 828, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 832, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 843, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 809) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 812) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 813) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 814) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 815) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 818) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 819) h rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 821) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 822) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 823) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 824) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 825) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 826) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 827) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 828) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 831) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 832) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v697 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 833) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 834) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 835) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 836) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 837) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 839) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 840) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 841) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 843) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 844) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 845) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 847) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [x673]) (w := x673) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (195, x195), (643, q.ptr), (648, x648), (653, x653), (659, x659), (661, x661), (663, (steps k)), (671, x671), (672, (1 - v / 4 % 2)), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, (y % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1)), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32)), (709, 0), (710, x673)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read00 (h : Setup k d) {x13 x25 x195 x643 x648 x653 x659 x661 x663 x671 x672 x673 x674 x677 x678 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 964 m 2 q [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, 1), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 809 m 2 q [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, x678)] (⟨(v + 1), 0, 815, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 818, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 827, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 828, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 832, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 809) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 812) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 813) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 814) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 815) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 818) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 819) h rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 821) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 822) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 823) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 824) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 825) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 826) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 827) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 828) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 831) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 832) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v697 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (675, (v % 2)), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, 1), (690, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 833) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 834) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, 1), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_a (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 : Nat} {v y j g : Nat} (hj : j < steps k)
    (cont : ∀ u869 z869 : Nat, Go k d t a n 870 (m + 1) 2 { q with fl := u869 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (725, 0), (726, z869), (727, u869)] F) :
    Go k d t a (n + 21) 849 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (674, x674), (676, x676), (677, (g / 8 % 2)), (678, ((y + j) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (710, (g % 8))] (⟨(v + 1), (j + 1), 853, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 854, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 855, m, .fence .tcAfter, false⟩ :: ⟨(v + 1), (j + 1), 869, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 849) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 851) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 852) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 853) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 854) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 855) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 856) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [((y + j) % 2 ^ 32), 1]) (w := ((y + (j + 1)) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 858) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 859) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 860) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 861) (ns := [(g / 8 % 2), (ind (g % 8 = 7))]) (w := ((g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 862) (ns := [(g % 8), 10]) (w := (1024 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 863) (ns := [(1024 * (g % 8)), 66688]) (w := (1024 * (g % 8) + 66688)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 864) (ns := [(g % 8), 9]) (w := (512 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [(512 * (g % 8)), 74880]) (w := (512 * (g % 8) + 74880)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 867) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 868) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 869) h rfl rfl rfl (by omega) rfl fun u869 z869 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (725, 0), (726, z869), (727, u869)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u869 z869

theorem mul_b01 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u885 z885 : Nat, Go k d t a n 886 (m + 1) 2 { q with fl := u885 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (740, 0), (741, z885), (742, u885)] F) :
    Go k d t a (n + 16) 870 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (725, 0), (726, z), (727, u)] (⟨(v + 1), (j + 1), 881, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 885, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 870) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 871) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 873) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 874) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 875) (ns := [(512 * (g % 8) + 74880), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 876) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.alu (pc := 877) (ns := [(1024 * (g % 8) + 66688), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 878) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [(ind (j ≠ 0)), 0]) (w := (ind (j ≠ 0))) h rfl rfl rfl rfl rfl indNe0 ?_
  refine Go.mma (pc := 881) (s := (g % 8)) (c := (v % 4)) (g := 0) (acc := (decide (j ≠ 0))) (e := (ind (j ≠ 0))) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl (by simp [ind]) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 882) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 883) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 884) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 885) h rfl rfl rfl (by omega) rfl fun u885 z885 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (740, 0), (741, z885), (742, u885)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u885 z885

theorem mul_b00 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u885 z885 : Nat, Go k d t a n 886 (m + 1) 2 { q with fl := u885 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (740, 0), (741, z885), (742, u885)] F) :
    Go k d t a (n + 9) 870 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (725, 0), (726, z), (727, u)] (⟨(v + 1), (j + 1), 881, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 885, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 870) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 871) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 872) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 873) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 882) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 883) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 884) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 885) h rfl rfl rfl (by omega) rfl fun u885 z885 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (740, 0), (741, z885), (742, u885)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u885 z885

theorem mul_b11 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u904 z904 : Nat, Go k d t a n 905 (m + 1) 2 { q with fl := u904 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (757, 0), (759, z904), (760, u904)] F) :
    Go k d t a (n + 19) 886 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (740, 0), (741, z), (742, u)] (⟨(v + 1), (j + 1), 900, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 904, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 886) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 887) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 889) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 890) (ns := [(512 * (g % 8) + 74880), 2]) (w := (512 * (g % 8) + 74882)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 891) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [(512 * (g % 8) + 74882), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 893) (ns := [(1024 * (g % 8) + 66688), 2]) (w := (1024 * (g % 8) + 66690)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 894) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [(1024 * (g % 8) + 66690), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 896) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 898) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 900) (s := (g % 8)) (c := (v % 4)) (g := 1) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 901) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 902) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 904) h rfl rfl rfl (by omega) rfl fun u904 z904 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (757, 0), (759, z904), (760, u904)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u904 z904

theorem mul_b10 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u904 z904 : Nat, Go k d t a n 905 (m + 1) 2 { q with fl := u904 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (757, 0), (759, z904), (760, u904)] F) :
    Go k d t a (n + 9) 886 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (740, 0), (741, z), (742, u)] (⟨(v + 1), (j + 1), 900, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 904, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 886) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 887) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 889) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 901) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 902) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 904) h rfl rfl rfl (by omega) rfl fun u904 z904 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (757, 0), (759, z904), (760, u904)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u904 z904

theorem mul_b21 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u925 z925 : Nat, Go k d t a n 926 (m + 1) 2 { q with fl := u925 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 66694)), (775, (512 * (g % 8) + 74886)), (777, 0), (779, z925), (780, u925)] F) :
    Go k d t a (n + 21) 905 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (757, 0), (759, z), (760, u)] (⟨(v + 1), (j + 1), 919, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 925, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 905) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 906) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 907) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 908) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 909) (ns := [(512 * (g % 8) + 74880), 4]) (w := (512 * (g % 8) + 74884)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 910) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 911) (ns := [(512 * (g % 8) + 74884), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 912) (ns := [(1024 * (g % 8) + 66688), 4]) (w := (1024 * (g % 8) + 66692)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 913) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.alu (pc := 914) (ns := [(1024 * (g % 8) + 66692), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 915) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 916) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 917) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 918) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 919) (s := (g % 8)) (c := (v % 4)) (g := 2) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 920) (ns := [(1024 * (g % 8) + 66688), 6]) (w := (1024 * (g % 8) + 66694)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 921) (ns := [(512 * (g % 8) + 74880), 6]) (w := (512 * (g % 8) + 74886)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 925) h rfl rfl rfl (by omega) rfl fun u925 z925 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 66694)), (775, (512 * (g % 8) + 74886)), (777, 0), (779, z925), (780, u925)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u925 z925

theorem mul_b20 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u925 z925 : Nat, Go k d t a n 926 (m + 1) 2 { q with fl := u925 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 66694)), (775, (512 * (g % 8) + 74886)), (777, 0), (779, z925), (780, u925)] F) :
    Go k d t a (n + 11) 905 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (720, (1024 * (g % 8) + 66688)), (722, (512 * (g % 8) + 74880)), (757, 0), (759, z), (760, u)] (⟨(v + 1), (j + 1), 919, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 925, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 905) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 906) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 907) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 908) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 920) (ns := [(1024 * (g % 8) + 66688), 6]) (w := (1024 * (g % 8) + 66694)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 921) (ns := [(512 * (g % 8) + 74880), 6]) (w := (512 * (g % 8) + 74886)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 925) h rfl rfl rfl (by omega) rfl fun u925 z925 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 66694)), (775, (512 * (g % 8) + 74886)), (777, 0), (779, z925), (780, u925)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u925 z925

theorem mul_b31 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u942 z942 : Nat, Go k d t a n 943 (m + 1) 2 { q with fl := u942 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z942), (796, u942)] F) :
    Go k d t a (n + 17) 926 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 66694)), (775, (512 * (g % 8) + 74886)), (777, 0), (779, z), (780, u)] (⟨(v + 1), (j + 1), 938, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 942, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 926) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 927) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 928) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 929) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 930) (v := 4611756662049547392) h rfl rfl rfl ?_
  refine Go.alu (pc := 931) (ns := [(512 * (g % 8) + 74886), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 932) (v := 4611756662049539200) h rfl rfl rfl ?_
  refine Go.alu (pc := 933) (ns := [(1024 * (g % 8) + 66694), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 934) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 935) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 936) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 937) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 938) (s := (g % 8)) (c := (v % 4)) (g := 3) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 939) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 940) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 941) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 942) h rfl rfl rfl (by omega) rfl fun u942 z942 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z942), (796, u942)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u942 z942

theorem mul_b30 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u942 z942 : Nat, Go k d t a n 943 (m + 1) 2 { q with fl := u942 != 0 } [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z942), (796, u942)] F) :
    Go k d t a (n + 9) 926 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 66694)), (775, (512 * (g % 8) + 74886)), (777, 0), (779, z), (780, u)] (⟨(v + 1), (j + 1), 938, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 942, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 926) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 927) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 928) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 929) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 939) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 940) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 941) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 942) h rfl rfl rfl (by omega) rfl fun u942 z942 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z942), (796, u942)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u942 z942

theorem mul_c11 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 953 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (679, x679), (690, x690), (698, x698), (704, x704), (708, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 10) 943 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z), (796, u)] (⟨(v + 1), (j + 1), 948, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 943) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 944) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 946) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 948) (ds := [0, 1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 15) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 949) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 950) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 951) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 952) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (679, x679), (690, x690), (698, x698), (704, x704), (708, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c10 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 849 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j + 1 ≠ 0))), (710, ((g + 1) % 8))] F) :
    Go k d t a (n + 10) 943 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z), (796, u)] (⟨(v + 1), (j + 1), 948, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 943) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 944) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 946) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 948) (ds := [0, 1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 15) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 949) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 950) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 951) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 952) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j + 1 ≠ 0))), (710, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c01 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 953 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (679, x679), (690, x690), (698, x698), (704, x704), (708, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 9) 943 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z), (796, u)] (⟨(v + 1), (j + 1), 948, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 943) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 944) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 946) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 949) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 950) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 951) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 952) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (679, x679), (690, x690), (698, x698), (704, x704), (708, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c00 (h : Setup k d) {x13 x24 x25 x643 x663 x671 x672 x674 x676 x679 x690 x698 x704 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 849 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j + 1 ≠ 0))), (710, ((g + 1) % 8))] F) :
    Go k d t a (n + 9) 943 m 2 q [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (673, ((g + 1) % 8)), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (713, (adr (rk k t.1) (8 * (g % 8)))), (793, 0), (795, z), (796, u)] (⟨(v + 1), (j + 1), 948, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 943) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 944) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 946) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 949) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 950) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 951) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 952) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, 15), (643, x643), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, x663), (671, x671), (672, x672), (674, x674), (676, x676), (677, ((g + 1) / 8 % 2)), (678, ((y + (j + 1)) % 2 ^ 32)), (679, x679), (690, x690), (698, x698), (701, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (704, x704), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j + 1 ≠ 0))), (710, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_d (h : Setup k d) {x13 x24 x25 x195 x643 x648 x653 x659 x661 x663 x671 x672 x673 x674 x676 x677 x679 x690 x698 x708 : Nat} {v : Nat}
    (cont : ∀ u956 z956 : Nat, Go k d t a n 957 (m + 1) 2 { q with fl := u956 != 0 } [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, x676), (677, x677), (679, x679), (690, x690), (698, x698), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708), (801, 0), (803, z956), (804, u956)] F) :
    Go k d t a (n + 4) 953 m 2 q [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, x676), (677, x677), (679, x679), (690, x690), (698, x698), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708)] (⟨(v + 1), (S + 1), 956, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 953) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 954) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 955) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 956) h rfl rfl rfl (by omega) rfl fun u956 z956 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, x672), (673, x673), (674, x674), (676, x676), (677, x677), (679, x679), (690, x690), (698, x698), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708), (801, 0), (803, z956), (804, u956)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u956 z956

theorem mul_e01 (h : Setup k d) {x13 x25 x195 x643 x648 x653 x659 x661 x663 x673 x677 x679 x690 x708 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 964 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 3), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 957 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 3), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (679, x679), (690, x690), (698, ((v % 2) + 1)), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708), (801, 0), (803, z), (804, u)] (⟨(v + 1), (S + 1), 963, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 957) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 958) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [x708]) (w := x708) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 961) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 962) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 963) (ds := [0, 1]) (o := (8 * (v % 4) + 240)) (u := 3) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 3), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e00 (h : Setup k d) {x13 x25 x195 x643 x648 x653 x659 x661 x663 x673 x677 x679 x690 x708 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 964 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 3), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 957 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 3), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (679, x679), (690, x690), (698, ((v % 2) + 1)), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708), (801, 0), (803, z), (804, u)] (⟨(v + 1), (S + 1), 963, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 957) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 958) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [x708]) (w := x708) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 961) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 3), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e21 (h : Setup k d) {x13 x25 x195 x643 x648 x653 x659 x661 x663 x673 x677 x679 x690 x708 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 964 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 12), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 957 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 12), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (679, x679), (690, x690), (698, ((v % 2) + 1)), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708), (801, 0), (803, z), (804, u)] (⟨(v + 1), (S + 1), 963, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 957) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 958) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [x708]) (w := x708) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 961) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 962) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 963) (ds := [2, 3]) (o := (8 * (v % 4) + 240)) (u := 12) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 12), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e20 (h : Setup k d) {x13 x25 x195 x643 x648 x653 x659 x661 x663 x673 x677 x679 x690 x708 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 964 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 12), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 957 m 2 q [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 12), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (679, x679), (690, x690), (698, ((v % 2) + 1)), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, x708), (801, 0), (803, z), (804, u)] (⟨(v + 1), (S + 1), 963, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 957) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 958) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [x708]) (w := x708) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 961) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, 12), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x708), (679, x679), (690, x690), (698, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t1 (h : Setup k d) {x13 x24 x25 x195 x643 x648 x653 x659 x661 x663 x671 x673 x677 x678 x679 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 809 m 2 q [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, (1 - (v + 1) / 4 % 2)), (673, x673), (674, ((v + 1) % 4)), (675, ((v + 1) % 2)), (676, ((v + 1) / 2 % 2)), (677, x677), (678, x678)] F) :
    Go k d t a (n + 11) 964 m 2 q [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, x679), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 964) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 965) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 966) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 967) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 968) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 969) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 970) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 971) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 972) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 973) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 974) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, (1 - (v + 1) / 4 % 2)), (673, x673), (674, ((v + 1) % 4)), (675, ((v + 1) % 2)), (676, ((v + 1) / 2 % 2)), (677, x677), (678, x678)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t0 (h : Setup k d) {x13 x24 x25 x195 x643 x648 x653 x659 x661 x663 x671 x673 x677 x678 x679 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 975 m 2 q [(25, x25), (643, x643), (672, (1 - (v + 1) / 4 % 2)), (674, ((v + 1) % 4)), (679, x679)] F) :
    Go k d t a (n + 11) 964 m 2 q [(13, x13), (24, x24), (25, x25), (195, x195), (643, x643), (648, x648), (653, x653), (659, x659), (661, x661), (663, x663), (671, x671), (672, (1 - v / 4 % 2)), (673, x673), (674, (v % 4)), (676, (v / 2 % 2)), (677, x677), (678, x678), (679, x679), (690, (ind (more (a v) = true))), (698, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 964) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 965) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 966) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 967) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 968) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 969) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 970) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 971) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 972) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 973) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 974) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.sel (b' := [(25, x25), (643, x643), (672, (1 - (v + 1) / 4 % 2)), (674, ((v + 1) % 4)), (679, x679)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_end0 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 0) :
    Go k d t a 53 975 m 2 q [(25, 1), (643, q.ptr), (672, (1 - V / 4 % 2)), (674, (V % 4)), (679, 0)] (⟨(V + 1), 0, 975, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 982, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 991, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1000, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1009, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1019, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1020, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1021, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1026, (m + 1), .arrive 1 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1028, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.relinquish (pc := 975) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 976) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 977) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 979) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 980) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 981) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 982) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 983) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 984) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 985) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 986) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 987) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 988) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 989) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 990) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 991) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 992) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 993) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 994) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 995) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 996) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 997) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1000) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1001) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1002) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1003) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1004) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1005) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1006) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1007) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1009) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1010) h rfl rfl ?_
  refine Go.alu (pc := 1015) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1016) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1019) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1020) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1021) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 1022) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1023) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1024) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1025) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1026) (r := 1) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v858 =>  ?_
  refine Go.alu (pc := 1027) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1028) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1029) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)

theorem mul_end1 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 1) :
    Go k d t a 19 975 m 2 q [(25, 0), (643, q.ptr), (672, (1 - V / 4 % 2)), (674, (V % 4)), (679, 1)] (⟨(V + 1), 0, 975, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1014, (m + 1), .arrive 0 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1019, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1020, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1021, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1028, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.relinquish (pc := 975) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 976) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1011) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1012) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1013) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1014) (r := 0) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v849 =>  ?_
  refine Go.alu (pc := 1015) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1016) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1019) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1020) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1021) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 1022) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1027) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1028) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1029) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)

theorem mul_end2 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 2) :
    Go k d t a 53 975 m 2 q [(25, 3), (643, q.ptr), (672, (1 - V / 4 % 2)), (674, (V % 4)), (679, 0)] (⟨(V + 1), 0, 975, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 982, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 991, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1000, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1009, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1019, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1020, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1021, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1026, (m + 1), .arrive 3 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1028, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.relinquish (pc := 975) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 976) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 977) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 979) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 980) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 981) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 982) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 983) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 984) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 985) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 986) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 987) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 988) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 989) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 990) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 991) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 992) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 993) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 994) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 995) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 996) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 997) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1000) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1001) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1002) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1003) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1004) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1005) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1006) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1007) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1009) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1010) h rfl rfl ?_
  refine Go.alu (pc := 1015) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1016) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1019) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1020) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1021) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 1022) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1023) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1024) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1025) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1026) (r := 3) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v858 =>  ?_
  refine Go.alu (pc := 1027) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1028) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1029) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)

theorem mul_end3 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 3) :
    Go k d t a 19 975 m 2 q [(25, 2), (643, q.ptr), (672, (1 - V / 4 % 2)), (674, (V % 4)), (679, 1)] (⟨(V + 1), 0, 975, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1014, (m + 1), .arrive 2 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1019, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1020, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1021, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1028, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.relinquish (pc := 975) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 976) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1011) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1012) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1013) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1014) (r := 2) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v849 =>  ?_
  refine Go.alu (pc := 1015) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1016) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1019) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1020) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1021) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 1022) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1027) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1028) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1029) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)

end
end Lachesis.GemmSgl
