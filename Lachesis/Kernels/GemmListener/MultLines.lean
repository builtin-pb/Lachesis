import Kernels.GemmListener.MultBase

/-! # The multiplying warp, line by line

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem mul_in0 (h : Setup k d) (hr : rk k t.1 = 0)
    (cont : ∀ e823 : Nat, Go k d t a n 849 (m + 3) 2 { q with ptr := e823 } [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)] F) :
    Go k d t a (n + 41) 363 m 2 q [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (16, 0), (23, 0), (299, 1)] (⟨0, 0, 818, m, .alloc, false⟩ :: ⟨0, 0, 819, (m + 1), .wbar, false⟩ :: ⟨0, 0, 822, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 823, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 814) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 818) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 819) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 820) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 822) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 823) h rfl rfl rfl (by omega) ptrOpd fun e823 =>  ?_
  refine Go.alu (pc := 824) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 827) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 831) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (691, e823), (696, 4611756662049540224), (699, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 832) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 834) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 835) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 836) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 837) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 839) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 840) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 847) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e823

theorem mul_in1 (h : Setup k d) (hr : rk k t.1 = 1)
    (cont : ∀ e823 : Nat, Go k d t a n 849 (m + 3) 2 { q with ptr := e823 } [(13, (K k)), (24, 1), (25, 0), (200, 15), (201, 3), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)] F) :
    Go k d t a (n + 41) 363 m 2 q [(13, (K k)), (24, 1), (25, 0), (200, 15), (201, 3), (16, 0), (23, 1), (299, 1)] (⟨0, 0, 818, m, .alloc, false⟩ :: ⟨0, 0, 819, (m + 1), .wbar, false⟩ :: ⟨0, 0, 822, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 823, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 814) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 818) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 819) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 820) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 822) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 823) h rfl rfl rfl (by omega) ptrOpd fun e823 =>  ?_
  refine Go.alu (pc := 824) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 827) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 831) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (200, 15), (201, 3), (691, e823), (696, 4611756662049540224), (699, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 832) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 834) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 835) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 836) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 837) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 839) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 840) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 847) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (200, 15), (201, 3), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e823

theorem mul_in2 (h : Setup k d) (hr : rk k t.1 = 2)
    (cont : ∀ e823 : Nat, Go k d t a n 849 (m + 3) 2 { q with ptr := e823 } [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)] F) :
    Go k d t a (n + 41) 363 m 2 q [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (16, 0), (23, 2), (299, 1)] (⟨0, 0, 818, m, .alloc, false⟩ :: ⟨0, 0, 819, (m + 1), .wbar, false⟩ :: ⟨0, 0, 822, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 823, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [2, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 814) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 818) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 819) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 820) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 822) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 823) h rfl rfl rfl (by omega) ptrOpd fun e823 =>  ?_
  refine Go.alu (pc := 824) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 827) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 831) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (691, e823), (696, 4611756662049540224), (699, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 832) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 834) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 835) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 836) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 837) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 839) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 840) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 847) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e823

theorem mul_in3 (h : Setup k d) (hr : rk k t.1 = 3)
    (cont : ∀ e823 : Nat, Go k d t a n 849 (m + 3) 2 { q with ptr := e823 } [(13, (K k)), (24, 1), (25, 2), (200, 15), (201, 12), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)] F) :
    Go k d t a (n + 41) 363 m 2 q [(13, (K k)), (24, 1), (25, 2), (200, 15), (201, 12), (16, 0), (23, 3), (299, 1)] (⟨0, 0, 818, m, .alloc, false⟩ :: ⟨0, 0, 819, (m + 1), .wbar, false⟩ :: ⟨0, 0, 822, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 823, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 716) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 814) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 815) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 816) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 817) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 818) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 819) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 820) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 822) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 823) h rfl rfl rfl (by omega) ptrOpd fun e823 =>  ?_
  refine Go.alu (pc := 824) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 827) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 828) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 831) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (200, 15), (201, 12), (691, e823), (696, 4611756662049540224), (699, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 832) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 834) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 835) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 836) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 837) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 839) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 840) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 844) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 847) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (200, 15), (201, 12), (691, e823), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, 1), (713, 0), (714, 0), (715, 0), (716, 0), (717, 0), (718, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e823

theorem mul_read11 (h : Setup k d) {x25 x200 x201 x696 x701 x707 x709 : Nat} {v y g : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 897 m 2 q [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32)), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1)), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32)), (755, 0), (756, (steps k)), (757, (g % 8))] F) :
    Go k d t a (n + 48) 849 m 2 q [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32))] (⟨(v + 1), 0, 855, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 858, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 867, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 868, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 872, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 882, m, .query (fullAt (g % 8)) (odd (g / 8 + 1)) .cta, false⟩ :: ⟨(v + 1), 0, 890, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 849) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 850) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 852) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 853) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 854) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 855) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 856) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 858) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 859) h rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 861) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 862) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 863) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 864) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 865) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 866) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 867) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 868) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 871) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 872) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v737 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32)), (719, 0), (730, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 873) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 874) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 875) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 876) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 877) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 878) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 880) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 881) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 882) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v745 =>  ?_
  refine Go.any (pc := 883) (ns := [1, 0, v745]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v746 _ =>  ?_
  refine Go.alu (pc := 884) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 885) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 886) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 887) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 888) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 889) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 890) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 891) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 892) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 893) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 894) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [(steps k)]) (w := (steps k)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32)), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1)), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32)), (755, 0), (756, (steps k)), (757, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read10 (h : Setup k d) {x13 x25 x200 x201 x691 x696 x701 x706 x707 x709 x711 x712 x713 x716 x717 x718 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 1022 m 2 q [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 849 m 2 q [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (714, (v % 2)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718)] (⟨(v + 1), 0, 855, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 858, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 867, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 868, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 872, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 849) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 850) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 852) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 853) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 854) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 855) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 856) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 858) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 859) h rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 861) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 862) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 863) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 864) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 865) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 866) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 867) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 868) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 871) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 872) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v737 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (714, (v % 2)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (719, 1), (730, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 873) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 874) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read01 (h : Setup k d) {x25 x200 x201 x696 x701 x707 x709 : Nat} {v y g : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 897 m 2 q [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32)), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1)), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32)), (755, 0), (756, (steps k)), (757, (g % 8))] F) :
    Go k d t a (n + 48) 849 m 2 q [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32))] (⟨(v + 1), 0, 855, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 858, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 867, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 868, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 872, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 882, m, .query (fullAt (g % 8)) (odd (g / 8 + 1)) .cta, false⟩ :: ⟨(v + 1), 0, 890, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 849) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 850) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 852) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 853) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 854) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 855) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 856) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 858) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 859) h rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 861) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 862) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 863) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 864) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 865) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 866) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 867) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 868) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 871) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 872) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v737 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32)), (719, 0), (730, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 873) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 874) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 875) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 876) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 877) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 878) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 879) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 880) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 881) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 882) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v745 =>  ?_
  refine Go.any (pc := 883) (ns := [1, 0, v745]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v746 _ =>  ?_
  refine Go.alu (pc := 884) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 885) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 886) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 887) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 888) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 889) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 890) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 891) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 892) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 893) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 894) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 895) (ns := [(steps k)]) (w := (steps k)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [(g % 8)]) (w := (g % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (200, x200), (201, x201), (691, q.ptr), (696, x696), (701, x701), (706, (steps k)), (707, x707), (709, x709), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32)), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1)), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32)), (755, 0), (756, (steps k)), (757, (g % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read00 (h : Setup k d) {x13 x25 x200 x201 x691 x696 x701 x706 x707 x709 x711 x712 x713 x716 x717 x718 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1022 m 2 q [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 849 m 2 q [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (714, (v % 2)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718)] (⟨(v + 1), 0, 855, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 858, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 867, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 868, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 872, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 849) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 850) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 852) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 853) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 854) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 855) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 856) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 857) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 858) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 859) h rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 861) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 862) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 863) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 864) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 865) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 866) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 867) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 868) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 871) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 872) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v737 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (714, (v % 2)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (719, 1), (730, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 873) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 874) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_a1 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 : Nat} {v y j g : Nat} (hj : j < steps k) (hl : j + 1 = steps k)
    (cont : ∀ u926 z926 : Nat, Go k d t a n 927 (m + 1) 2 { q with fl := u926 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (779, 0), (780, z926), (781, u926)] F) :
    Go k d t a (n + 25) 897 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (717, (g / 8 % 2)), (718, ((y + j) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (757, (g % 8))] (⟨(v + 1), (j + 1), 901, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 902, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 903, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (j + 1), 904, m, .fence (.restricted (.sharedCta false)), false⟩ :: ⟨(v + 1), (j + 1), 905, m, .fence .tcAfter, false⟩ :: ⟨(v + 1), (j + 1), 926, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 897) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 898) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 899) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 900) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 901) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 902) h rfl rfl rfl (by omega) nofun ?_
  refine Go.wait (pc := 903) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 904) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 905) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 906) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 907) (ns := [((y + j) % 2 ^ 32), 1]) (w := ((y + (j + 1)) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 908) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 909) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 910) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 911) (ns := [(g / 8 % 2), (ind (g % 8 = 7))]) (w := ((g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 912) (ns := [(steps k - j), 1]) (w := 1) h rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 913) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 919) (ns := [(g % 8), 10]) (w := (1024 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 920) (ns := [(1024 * (g % 8)), 67712]) (w := (1024 * (g % 8) + 67712)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 921) (ns := [(g % 8), 9]) (w := (512 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [(512 * (g % 8)), 75904]) (w := (512 * (g % 8) + 75904)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 923) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (777, 4294967295), (779, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.elect (pc := 926) h rfl rfl rfl (by omega) rfl fun u926 z926 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (779, 0), (780, z926), (781, u926)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u926 z926

theorem mul_a0 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 : Nat} {v y j g : Nat} (hj : j < steps k) (hl : ¬j + 1 = steps k)
    (cont : ∀ u926 z926 : Nat, Go k d t a n 927 (m + 1) 2 { q with fl := u926 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (779, 0), (780, z926), (781, u926)] F) :
    Go k d t a (n + 30) 897 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (717, (g / 8 % 2)), (718, ((y + j) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (757, (g % 8))] (⟨(v + 1), (j + 1), 901, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 902, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 903, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (j + 1), 904, m, .fence (.restricted (.sharedCta false)), false⟩ :: ⟨(v + 1), (j + 1), 905, m, .fence .tcAfter, false⟩ :: ⟨(v + 1), (j + 1), 917, m, .query (fullAt ((g + 1) % 8)) (odd ((g + 1) / 8 + 1)) .cta, false⟩ :: ⟨(v + 1), (j + 1), 926, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 897) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 898) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 899) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 900) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 901) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 902) h rfl rfl rfl (by omega) nofun ?_
  refine Go.wait (pc := 903) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 904) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 905) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 906) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 907) (ns := [((y + j) % 2 ^ 32), 1]) (w := ((y + (j + 1)) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 908) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 909) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 910) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 911) (ns := [(g / 8 % 2), (ind (g % 8 = 7))]) (w := ((g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 912) (ns := [(steps k - j), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_eq ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 913) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 914) (ns := [((g + 1) % 8), 3]) (w := (8 * ((g + 1) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 915) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 916) (ns := [(adr (rk k t.1) 0), (8 * ((g + 1) % 8))]) (w := (adr (rk k t.1) (8 * ((g + 1) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.query (pc := 917) (r := (rk k t.1)) (o := (8 * ((g + 1) % 8))) (u := ((g + 1) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) fun v771 =>  ?_
  refine Go.any (pc := 918) (ns := [1, 0, v771]) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v772 _ =>  ?_
  refine Go.alu (pc := 919) (ns := [(g % 8), 10]) (w := (1024 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 920) (ns := [(1024 * (g % 8)), 67712]) (w := (1024 * (g % 8) + 67712)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (757, (g % 8)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 921) (ns := [(g % 8), 9]) (w := (512 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [(512 * (g % 8)), 75904]) (w := (512 * (g % 8) + 75904)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 923) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 925) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 926) h rfl rfl rfl (by omega) rfl fun u926 z926 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (779, 0), (780, z926), (781, u926)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u926 z926

theorem mul_b01 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u942 z942 : Nat, Go k d t a n 943 (m + 1) 2 { q with fl := u942 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (794, 0), (795, z942), (796, u942)] F) :
    Go k d t a (n + 16) 927 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (779, 0), (780, z), (781, u)] (⟨(v + 1), (j + 1), 938, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 942, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 927) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 928) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 929) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 930) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 931) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 932) (ns := [(512 * (g % 8) + 75904), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 933) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 934) (ns := [(1024 * (g % 8) + 67712), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 935) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 936) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 937) (ns := [(ind (j ≠ 0)), 0]) (w := (ind (j ≠ 0))) h rfl rfl rfl rfl rfl indNe0 ?_
  refine Go.mma (pc := 938) (s := (g % 8)) (c := (v % 4)) (g := 0) (acc := (decide (j ≠ 0))) (e := (ind (j ≠ 0))) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl (by simp [ind]) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 939) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 940) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 941) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 942) h rfl rfl rfl (by omega) rfl fun u942 z942 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (794, 0), (795, z942), (796, u942)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u942 z942

theorem mul_b00 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u942 z942 : Nat, Go k d t a n 943 (m + 1) 2 { q with fl := u942 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (794, 0), (795, z942), (796, u942)] F) :
    Go k d t a (n + 9) 927 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (779, 0), (780, z), (781, u)] (⟨(v + 1), (j + 1), 938, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 942, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 927) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 928) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 929) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 930) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 939) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 940) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 941) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 942) h rfl rfl rfl (by omega) rfl fun u942 z942 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (794, 0), (795, z942), (796, u942)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u942 z942

theorem mul_b11 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u961 z961 : Nat, Go k d t a n 962 (m + 1) 2 { q with fl := u961 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (811, 0), (813, z961), (814, u961)] F) :
    Go k d t a (n + 19) 943 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (794, 0), (795, z), (796, u)] (⟨(v + 1), (j + 1), 957, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 961, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 943) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 944) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 946) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 947) (ns := [(512 * (g % 8) + 75904), 2]) (w := (512 * (g % 8) + 75906)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 948) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 949) (ns := [(512 * (g % 8) + 75906), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 950) (ns := [(1024 * (g % 8) + 67712), 2]) (w := (1024 * (g % 8) + 67714)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 951) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 952) (ns := [(1024 * (g % 8) + 67714), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 953) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 954) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 955) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 956) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 957) (s := (g % 8)) (c := (v % 4)) (g := 1) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 958) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 961) h rfl rfl rfl (by omega) rfl fun u961 z961 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (811, 0), (813, z961), (814, u961)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u961 z961

theorem mul_b10 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u961 z961 : Nat, Go k d t a n 962 (m + 1) 2 { q with fl := u961 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (811, 0), (813, z961), (814, u961)] F) :
    Go k d t a (n + 9) 943 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (794, 0), (795, z), (796, u)] (⟨(v + 1), (j + 1), 957, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 961, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 943) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 944) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 945) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 946) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 958) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 961) h rfl rfl rfl (by omega) rfl fun u961 z961 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (811, 0), (813, z961), (814, u961)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u961 z961

theorem mul_b21 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u982 z982 : Nat, Go k d t a n 983 (m + 1) 2 { q with fl := u982 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (828, (1024 * (g % 8) + 67718)), (829, (512 * (g % 8) + 75910)), (832, 0), (833, z982), (834, u982)] F) :
    Go k d t a (n + 21) 962 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (811, 0), (813, z), (814, u)] (⟨(v + 1), (j + 1), 976, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 982, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 962) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 963) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 964) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 965) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 966) (ns := [(512 * (g % 8) + 75904), 4]) (w := (512 * (g % 8) + 75908)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 967) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 968) (ns := [(512 * (g % 8) + 75908), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 969) (ns := [(1024 * (g % 8) + 67712), 4]) (w := (1024 * (g % 8) + 67716)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 970) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 971) (ns := [(1024 * (g % 8) + 67716), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 972) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 974) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 975) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 976) (s := (g % 8)) (c := (v % 4)) (g := 2) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 977) (ns := [(1024 * (g % 8) + 67712), 6]) (w := (1024 * (g % 8) + 67718)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [(512 * (g % 8) + 75904), 6]) (w := (512 * (g % 8) + 75910)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 979) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 980) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 981) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 982) h rfl rfl rfl (by omega) rfl fun u982 z982 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (828, (1024 * (g % 8) + 67718)), (829, (512 * (g % 8) + 75910)), (832, 0), (833, z982), (834, u982)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u982 z982

theorem mul_b20 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u982 z982 : Nat, Go k d t a n 983 (m + 1) 2 { q with fl := u982 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (828, (1024 * (g % 8) + 67718)), (829, (512 * (g % 8) + 75910)), (832, 0), (833, z982), (834, u982)] F) :
    Go k d t a (n + 11) 962 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (774, (1024 * (g % 8) + 67712)), (776, (512 * (g % 8) + 75904)), (811, 0), (813, z), (814, u)] (⟨(v + 1), (j + 1), 976, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 982, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 962) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 963) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 964) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 965) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 977) (ns := [(1024 * (g % 8) + 67712), 6]) (w := (1024 * (g % 8) + 67718)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [(512 * (g % 8) + 75904), 6]) (w := (512 * (g % 8) + 75910)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 979) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 980) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 981) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 982) h rfl rfl rfl (by omega) rfl fun u982 z982 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (828, (1024 * (g % 8) + 67718)), (829, (512 * (g % 8) + 75910)), (832, 0), (833, z982), (834, u982)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u982 z982

theorem mul_b31 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u999 z999 : Nat, Go k d t a n 1000 (m + 1) 2 { q with fl := u999 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z999), (850, u999)] F) :
    Go k d t a (n + 17) 983 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (828, (1024 * (g % 8) + 67718)), (829, (512 * (g % 8) + 75910)), (832, 0), (833, z), (834, u)] (⟨(v + 1), (j + 1), 995, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 999, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 983) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 984) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 985) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 986) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 987) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 988) (ns := [(512 * (g % 8) + 75910), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 989) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 990) (ns := [(1024 * (g % 8) + 67718), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 991) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 992) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 993) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 994) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 995) (s := (g % 8)) (c := (v % 4)) (g := 3) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 996) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 997) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 998) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 999) h rfl rfl rfl (by omega) rfl fun u999 z999 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z999), (850, u999)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u999 z999

theorem mul_b30 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u999 z999 : Nat, Go k d t a n 1000 (m + 1) 2 { q with fl := u999 != 0 } [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z999), (850, u999)] F) :
    Go k d t a (n + 9) 983 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (828, (1024 * (g % 8) + 67718)), (829, (512 * (g % 8) + 75910)), (832, 0), (833, z), (834, u)] (⟨(v + 1), (j + 1), 995, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 999, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 983) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 984) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 985) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 986) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 996) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 997) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 998) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 999) h rfl rfl rfl (by omega) rfl fun u999 z999 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z999), (850, u999)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u999 z999

theorem mul_c11 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1011 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (730, x730), (738, x738), (750, x750), (754, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 11) 1000 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z), (850, u)] (⟨(v + 1), (j + 1), 1005, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 1000) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1001) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1002) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1003) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1004) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1005) (ds := [0, 1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 15) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 1006) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1007) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1009) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1010) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (730, x730), (738, x738), (750, x750), (754, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c10 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 897 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j + 1 ≠ 0))), (756, (steps k - (j + 1))), (757, ((g + 1) % 8))] F) :
    Go k d t a (n + 11) 1000 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z), (850, u)] (⟨(v + 1), (j + 1), 1005, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 1000) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1001) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1002) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1003) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1004) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1005) (ds := [0, 1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 15) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 1006) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1007) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1009) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1010) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j + 1 ≠ 0))), (756, (steps k - (j + 1))), (757, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c01 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1011 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (730, x730), (738, x738), (750, x750), (754, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 10) 1000 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z), (850, u)] (⟨(v + 1), (j + 1), 1005, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1000) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1001) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1002) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1003) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1006) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1007) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1009) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1010) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (730, x730), (738, x738), (750, x750), (754, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c00 (h : Setup k d) {x13 x24 x25 x201 x691 x706 x711 x712 x713 x715 x730 x738 x750 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 897 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j + 1 ≠ 0))), (756, (steps k - (j + 1))), (757, ((g + 1) % 8))] F) :
    Go k d t a (n + 10) 1000 m 2 q [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (716, ((g + 1) % 8)), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (756, (steps k - j)), (760, (adr (rk k t.1) (8 * (g % 8)))), (847, 0), (849, z), (850, u)] (⟨(v + 1), (j + 1), 1005, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1000) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1001) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1002) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1003) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1006) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1007) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1009) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1010) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, 15), (201, x201), (691, x691), (696, 4611756662049540224), (701, 4611756662049548416), (706, x706), (707, 67712), (709, 75904), (711, x711), (712, x712), (713, x713), (715, x715), (717, ((g + 1) / 8 % 2)), (718, ((y + (j + 1)) % 2 ^ 32)), (730, x730), (738, x738), (741, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (750, x750), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j + 1 ≠ 0))), (756, (steps k - (j + 1))), (757, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_d (h : Setup k d) {x13 x24 x25 x200 x201 x691 x696 x701 x706 x707 x709 x711 x712 x713 x715 x716 x717 x730 x738 x754 : Nat} {v : Nat}
    (cont : ∀ u1014 z1014 : Nat, Go k d t a n 1015 (m + 1) 2 { q with fl := u1014 != 0 } [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, x715), (716, x716), (717, x717), (730, x730), (738, x738), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754), (856, 0), (857, z1014), (858, u1014)] F) :
    Go k d t a (n + 4) 1011 m 2 q [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, x715), (716, x716), (717, x717), (730, x730), (738, x738), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754)] (⟨(v + 1), (S + 1), 1014, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1011) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1012) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1013) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1014) h rfl rfl rfl (by omega) rfl fun u1014 z1014 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, x712), (713, x713), (715, x715), (716, x716), (717, x717), (730, x730), (738, x738), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754), (856, 0), (857, z1014), (858, u1014)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u1014 z1014

theorem mul_e01 (h : Setup k d) {x13 x25 x200 x691 x696 x701 x706 x707 x709 x711 x716 x717 x730 x754 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1022 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 3), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 1015 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 3), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (730, x730), (738, ((v % 2) + 1)), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754), (856, 0), (857, z), (858, u)] (⟨(v + 1), (S + 1), 1021, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 1015) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1016) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1017) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [x754]) (w := x754) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1019) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1020) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1021) (ds := [0, 1]) (o := (8 * (v % 4) + 240)) (u := 3) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (200, x200), (201, 3), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e00 (h : Setup k d) {x13 x25 x200 x691 x696 x701 x706 x707 x709 x711 x716 x717 x730 x754 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1022 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 3), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 1015 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 3), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (730, x730), (738, ((v % 2) + 1)), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754), (856, 0), (857, z), (858, u)] (⟨(v + 1), (S + 1), 1021, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1015) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1016) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1017) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [x754]) (w := x754) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1019) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (200, x200), (201, 3), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e21 (h : Setup k d) {x13 x25 x200 x691 x696 x701 x706 x707 x709 x711 x716 x717 x730 x754 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1022 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 12), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 1015 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 12), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (730, x730), (738, ((v % 2) + 1)), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754), (856, 0), (857, z), (858, u)] (⟨(v + 1), (S + 1), 1021, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 1015) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1016) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1017) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [x754]) (w := x754) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1019) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1020) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1021) (ds := [2, 3]) (o := (8 * (v % 4) + 240)) (u := 12) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (200, x200), (201, 12), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e20 (h : Setup k d) {x13 x25 x200 x691 x696 x701 x706 x707 x709 x711 x716 x717 x730 x754 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1022 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 12), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 1015 m 2 q [(13, x13), (24, 0), (25, x25), (200, x200), (201, 12), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (730, x730), (738, ((v % 2) + 1)), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, x754), (856, 0), (857, z), (858, u)] (⟨(v + 1), (S + 1), 1021, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1015) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1016) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1017) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [x754]) (w := x754) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1019) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (200, x200), (201, 12), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x754), (730, x730), (738, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t1 (h : Setup k d) {x13 x24 x25 x200 x201 x691 x696 x701 x706 x707 x709 x711 x716 x717 x718 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 849 m 2 q [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - (v + 1) / 4 % 2)), (713, ((v + 1) % 4)), (714, ((v + 1) % 2)), (715, ((v + 1) / 2 % 2)), (716, x716), (717, x717), (718, x718)] F) :
    Go k d t a (n + 11) 1022 m 2 q [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1022) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1023) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 1024) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1025) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1026) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1027) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1028) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1029) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1030) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1031) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 1032) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - (v + 1) / 4 % 2)), (713, ((v + 1) % 4)), (714, ((v + 1) % 2)), (715, ((v + 1) / 2 % 2)), (716, x716), (717, x717), (718, x718)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t0 (h : Setup k d) {x13 x24 x25 x200 x201 x691 x696 x701 x706 x707 x709 x711 x716 x717 x718 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1033 m 2 q [(24, x24), (25, x25), (691, x691), (712, (1 - (v + 1) / 4 % 2)), (713, ((v + 1) % 4))] F) :
    Go k d t a (n + 11) 1022 m 2 q [(13, x13), (24, x24), (25, x25), (200, x200), (201, x201), (691, x691), (696, x696), (701, x701), (706, x706), (707, x707), (709, x709), (711, x711), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, x716), (717, x717), (718, x718), (730, (ind (more (a v) = true))), (738, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1022) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1023) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 1024) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1025) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1026) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1027) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1028) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1029) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1030) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1031) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 1032) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.sel (b' := [(24, x24), (25, x25), (691, x691), (712, (1 - (v + 1) / 4 % 2)), (713, ((v + 1) % 4))]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_end0 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 0) :
    Go k d t a 55 1033 m 2 q [(24, 0), (25, 1), (691, q.ptr), (712, (1 - V / 4 % 2)), (713, (V % 4))] (⟨(V + 1), 0, 1034, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1041, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1050, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1059, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1068, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1078, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1079, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1086, (m + 1), .arrive 1 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1088, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1033) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1034) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 1035) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1036) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1037) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1038) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1039) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1040) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1041) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1042) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1043) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1044) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1045) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1046) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1047) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1048) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1049) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1050) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1051) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1052) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1053) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1054) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1055) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1056) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1057) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1058) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1059) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1060) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1061) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1062) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1063) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1064) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1065) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1066) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1067) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1068) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1069) h rfl rfl ?_
  refine Go.alu (pc := 1074) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1075) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1076) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1077) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1078) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1079) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1080) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1081) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1082) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1083) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1084) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1085) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1086) (r := 1) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v914 =>  ?_
  refine Go.alu (pc := 1087) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1088) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1089) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

theorem mul_end1 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 1) :
    Go k d t a 21 1033 m 2 q [(24, 1), (25, 0), (691, q.ptr), (712, (1 - V / 4 % 2)), (713, (V % 4))] (⟨(V + 1), 0, 1034, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1073, (m + 1), .arrive 0 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1078, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1079, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1088, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1033) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1034) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 1035) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1070) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1071) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1072) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1073) (r := 0) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v904 =>  ?_
  refine Go.alu (pc := 1074) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1075) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1076) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1077) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1078) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1079) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1080) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1081) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1082) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1087) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1088) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1089) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

theorem mul_end2 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 2) :
    Go k d t a 55 1033 m 2 q [(24, 0), (25, 3), (691, q.ptr), (712, (1 - V / 4 % 2)), (713, (V % 4))] (⟨(V + 1), 0, 1034, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1041, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1050, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1059, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1068, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1078, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1079, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1086, (m + 1), .arrive 3 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1088, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1033) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1034) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 1035) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1036) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1037) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1038) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1039) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1040) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1041) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1042) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1043) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1044) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1045) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1046) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1047) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1048) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1049) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1050) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1051) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1052) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1053) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1054) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1055) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1056) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1057) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1058) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1059) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1060) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1061) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1062) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1063) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1064) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1065) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1066) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1067) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1068) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1069) h rfl rfl ?_
  refine Go.alu (pc := 1074) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1075) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1076) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1077) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1078) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1079) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1080) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1081) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1082) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1083) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1084) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1085) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1086) (r := 3) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v914 =>  ?_
  refine Go.alu (pc := 1087) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1088) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1089) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

theorem mul_end3 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 3) :
    Go k d t a 21 1033 m 2 q [(24, 1), (25, 2), (691, q.ptr), (712, (1 - V / 4 % 2)), (713, (V % 4))] (⟨(V + 1), 0, 1034, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1073, (m + 1), .arrive 2 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1078, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1079, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1088, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1033) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1034) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 1035) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1070) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1071) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1072) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1073) (r := 2) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v904 =>  ?_
  refine Go.alu (pc := 1074) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1075) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1076) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1077) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1078) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1079) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1080) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1081) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1082) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1087) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1088) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1089) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

end
end Lachesis.GemmListener
