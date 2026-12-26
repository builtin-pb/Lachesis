import Kernels.Gemm.MultBase

/-! # The multiplying warp, line by line

Written by `scripts/multiplying.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem mul_in0 (h : Setup k d) (hr : rk k t.1 = 0)
    (cont : ∀ e835 : Nat, Go k d t a n 862 (m + 3) 2 { q with ptr := e835 } [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)] F) :
    Go k d t a (n + 42) 381 m 2 q [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (16, 0), (23, 0), (318, 1)] (⟨0, 0, 830, m, .alloc, false⟩ :: ⟨0, 0, 831, (m + 1), .wbar, false⟩ :: ⟨0, 0, 834, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 835, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 381) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 729) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 825) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 826) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 828) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 829) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 830) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 831) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 832) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 834) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 835) h rfl rfl rfl (by omega) ptrOpd fun e835 =>  ?_
  refine Go.alu (pc := 836) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 837) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 839) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (700, e835), (705, 4611756662049540224), (708, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 844) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 847) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 849) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 851) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.unpack (pc := 852) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 853) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 854) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 855) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 858) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e835

theorem mul_in1 (h : Setup k d) (hr : rk k t.1 = 1)
    (cont : ∀ e835 : Nat, Go k d t a n 862 (m + 3) 2 { q with ptr := e835 } [(13, (K k)), (24, 1), (25, 0), (215, 10), (216, 3), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)] F) :
    Go k d t a (n + 42) 381 m 2 q [(13, (K k)), (24, 1), (25, 0), (215, 10), (216, 3), (16, 0), (23, 1), (318, 1)] (⟨0, 0, 830, m, .alloc, false⟩ :: ⟨0, 0, 831, (m + 1), .wbar, false⟩ :: ⟨0, 0, 834, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 835, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 381) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 729) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 825) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 826) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 828) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 829) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 830) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 831) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 832) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 834) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 835) h rfl rfl rfl (by omega) ptrOpd fun e835 =>  ?_
  refine Go.alu (pc := 836) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 837) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 839) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (215, 10), (216, 3), (700, e835), (705, 4611756662049540224), (708, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 844) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 847) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 849) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 851) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.unpack (pc := 852) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 853) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 854) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 855) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 858) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (215, 10), (216, 3), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e835

theorem mul_in2 (h : Setup k d) (hr : rk k t.1 = 2)
    (cont : ∀ e835 : Nat, Go k d t a n 862 (m + 3) 2 { q with ptr := e835 } [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)] F) :
    Go k d t a (n + 42) 381 m 2 q [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (16, 0), (23, 2), (318, 1)] (⟨0, 0, 830, m, .alloc, false⟩ :: ⟨0, 0, 831, (m + 1), .wbar, false⟩ :: ⟨0, 0, 834, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 835, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 381) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [2, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 729) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 825) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 826) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 828) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 829) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 830) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 831) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 832) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 834) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 835) h rfl rfl rfl (by omega) ptrOpd fun e835 =>  ?_
  refine Go.alu (pc := 836) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 837) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 839) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (700, e835), (705, 4611756662049540224), (708, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 844) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 847) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 849) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 851) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.unpack (pc := 852) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 853) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 854) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 855) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 858) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e835

theorem mul_in3 (h : Setup k d) (hr : rk k t.1 = 3)
    (cont : ∀ e835 : Nat, Go k d t a n 862 (m + 3) 2 { q with ptr := e835 } [(13, (K k)), (24, 1), (25, 2), (215, 10), (216, 12), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)] F) :
    Go k d t a (n + 42) 381 m 2 q [(13, (K k)), (24, 1), (25, 2), (215, 10), (216, 12), (16, 0), (23, 3), (318, 1)] (⟨0, 0, 830, m, .alloc, false⟩ :: ⟨0, 0, 831, (m + 1), .wbar, false⟩ :: ⟨0, 0, 834, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 835, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 381) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 726) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 727) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 728) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 729) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 825) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 826) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 827) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 828) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 829) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 830) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 831) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 832) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 834) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 835) h rfl rfl rfl (by omega) ptrOpd fun e835 =>  ?_
  refine Go.alu (pc := 836) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 837) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 838) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 839) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 840) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 841) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (215, 10), (216, 12), (700, e835), (705, 4611756662049540224), (708, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 844) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 845) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 846) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 847) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 848) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 849) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 851) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.unpack (pc := 852) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 853) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 854) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 855) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 856) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 857) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 858) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 860) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (215, 10), (216, 12), (700, e835), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, 1), (723, 0), (724, 0), (725, 0), (726, 0), (727, 0), (728, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e835

theorem mul_read11 (h : Setup k d) {x25 x215 x216 x705 x710 x717 x719 x726 x727 : Nat} {v y : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 904 m 2 q [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (727, x727), (728, (y % 2 ^ 32)), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1)), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32)), (759, 0), (760, (steps k)), (761, x726), (762, 0)] F) :
    Go k d t a (n + 42) 862 m 2 q [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, (y % 2 ^ 32))] (⟨(v + 1), 0, 868, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 871, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 880, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 881, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 885, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 896, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 862) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 863) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 864) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 865) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 868) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 871) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 872) h rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 874) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 875) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 876) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 877) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 878) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 879) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 880) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 881) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 882) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 883) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 884) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 885) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v747 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, (y % 2 ^ 32)), (729, 0), (740, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 886) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 887) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 889) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 890) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 891) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 892) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 893) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 894) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 895) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 896) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 897) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 898) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 900) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [(steps k)]) (w := (steps k)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 902) (ns := [x726]) (w := x726) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (727, x727), (728, (y % 2 ^ 32)), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1)), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32)), (759, 0), (760, (steps k)), (761, x726), (762, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read10 (h : Setup k d) {x13 x25 x215 x216 x700 x705 x710 x715 x716 x717 x719 x721 x722 x723 x726 x727 x728 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 1023 m 2 q [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 862 m 2 q [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728)] (⟨(v + 1), 0, 868, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 871, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 880, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 881, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 885, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 862) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 863) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 864) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 865) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 868) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 871) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 872) h rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 874) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 875) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 876) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 877) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 878) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 879) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 880) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 881) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 882) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 883) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 884) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 885) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v747 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (729, 1), (740, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 886) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 887) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read01 (h : Setup k d) {x25 x215 x216 x705 x710 x717 x719 x726 x727 : Nat} {v y : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 904 m 2 q [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (727, x727), (728, (y % 2 ^ 32)), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1)), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32)), (759, 0), (760, (steps k)), (761, x726), (762, 0)] F) :
    Go k d t a (n + 42) 862 m 2 q [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, (y % 2 ^ 32))] (⟨(v + 1), 0, 868, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 871, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 880, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 881, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 885, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 896, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 862) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 863) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 864) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 865) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 868) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 871) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 872) h rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 874) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 875) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 876) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 877) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 878) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 879) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 880) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 881) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 882) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 883) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 884) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 885) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v747 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, (y % 2 ^ 32)), (729, 0), (740, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 886) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 887) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 889) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 890) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 891) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 892) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 893) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 894) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 895) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 896) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 897) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 898) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 899) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 900) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [(steps k)]) (w := (steps k)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 902) (ns := [x726]) (w := x726) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (215, x215), (216, x216), (700, q.ptr), (705, x705), (710, x710), (715, (steps k)), (716, 0), (717, x717), (719, x719), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (727, x727), (728, (y % 2 ^ 32)), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1)), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32)), (759, 0), (760, (steps k)), (761, x726), (762, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read00 (h : Setup k d) {x13 x25 x215 x216 x700 x705 x710 x715 x716 x717 x719 x721 x722 x723 x726 x727 x728 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1023 m 2 q [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 862 m 2 q [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728)] (⟨(v + 1), 0, 868, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 871, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 880, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 881, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 885, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 862) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 863) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 864) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 865) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 866) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 867) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 868) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 869) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 871) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 872) h rfl rfl rfl ?_
  refine Go.alu (pc := 873) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 874) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 875) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 876) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 877) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 878) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 879) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 880) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 881) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 882) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 883) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 884) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 885) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v747 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (724, (v % 2)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (729, 1), (740, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 886) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 887) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_a (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 : Nat} {v y j g : Nat} (hj : j < steps k)
    (cont : ∀ u925 z925 : Nat, Go k d t a n 926 (m + 1) 2 { q with fl := u925 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (777, 0), (778, z925), (779, u925)] F) :
    Go k d t a (n + 22) 904 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, (g / 8 % 2)), (728, ((y + j) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (761, (g % 8)), (762, 0)] (⟨(v + 1), (j + 1), 909, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (j + 1), 910, m, .fence .tcAfter, false⟩ :: ⟨(v + 1), (j + 1), 925, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 904) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 905) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 906) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 907) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 908) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 909) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 910) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 911) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 912) (ns := [((y + j) % 2 ^ 32), 1]) (w := ((y + (j + 1)) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 913) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 914) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 915) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 916) (ns := [(g / 8 % 2), (ind (g % 8 = 7))]) (w := ((g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 917) (ns := [(steps k - j), 1]) (w := (ind (steps k - j = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 918) (ns := [(g % 8), 10]) (w := (1024 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 919) (ns := [(1024 * (g % 8)), 67712]) (w := (1024 * (g % 8) + 67712)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 920) (ns := [(g % 8), 9]) (w := (512 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 921) (ns := [(512 * (g % 8)), 75904]) (w := (512 * (g % 8) + 75904)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 922) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 923) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 925) h rfl rfl rfl (by omega) rfl fun u925 z925 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (777, 0), (778, z925), (779, u925)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u925 z925

theorem mul_b01 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u941 z941 : Nat, Go k d t a n 942 (m + 1) 2 { q with fl := u941 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (792, 0), (793, z941), (794, u941)] F) :
    Go k d t a (n + 16) 926 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (777, 0), (778, z), (779, u)] (⟨(v + 1), (j + 1), 937, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 941, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 926) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 927) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 928) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 929) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 930) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 931) (ns := [(512 * (g % 8) + 75904), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 932) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 933) (ns := [(1024 * (g % 8) + 67712), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 934) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 935) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 936) (ns := [(ind (j ≠ 0)), 0]) (w := (ind (j ≠ 0))) h rfl rfl rfl rfl rfl indNe0 ?_
  refine Go.mma (pc := 937) (s := (g % 8)) (c := (v % 4)) (g := 0) (acc := (decide (j ≠ 0))) (e := (ind (j ≠ 0))) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl (by simp [ind]) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 938) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 939) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 940) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 941) h rfl rfl rfl (by omega) rfl fun u941 z941 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (792, 0), (793, z941), (794, u941)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u941 z941

theorem mul_b00 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u941 z941 : Nat, Go k d t a n 942 (m + 1) 2 { q with fl := u941 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (792, 0), (793, z941), (794, u941)] F) :
    Go k d t a (n + 9) 926 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (777, 0), (778, z), (779, u)] (⟨(v + 1), (j + 1), 937, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 941, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 926) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 927) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 928) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 929) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 938) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 939) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 940) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 941) h rfl rfl rfl (by omega) rfl fun u941 z941 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (792, 0), (793, z941), (794, u941)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u941 z941

theorem mul_b11 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u960 z960 : Nat, Go k d t a n 961 (m + 1) 2 { q with fl := u960 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (810, 0), (811, z960), (812, u960)] F) :
    Go k d t a (n + 19) 942 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (792, 0), (793, z), (794, u)] (⟨(v + 1), (j + 1), 956, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 960, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 942) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 943) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 944) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 945) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 946) (ns := [(512 * (g % 8) + 75904), 2]) (w := (512 * (g % 8) + 75906)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 947) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 948) (ns := [(512 * (g % 8) + 75906), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 949) (ns := [(1024 * (g % 8) + 67712), 2]) (w := (1024 * (g % 8) + 67714)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 950) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 951) (ns := [(1024 * (g % 8) + 67714), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 952) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 953) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 954) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 955) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 956) (s := (g % 8)) (c := (v % 4)) (g := 1) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 957) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 960) h rfl rfl rfl (by omega) rfl fun u960 z960 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (810, 0), (811, z960), (812, u960)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u960 z960

theorem mul_b10 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u960 z960 : Nat, Go k d t a n 961 (m + 1) 2 { q with fl := u960 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (810, 0), (811, z960), (812, u960)] F) :
    Go k d t a (n + 9) 942 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (792, 0), (793, z), (794, u)] (⟨(v + 1), (j + 1), 956, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 960, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 942) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 943) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 944) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 945) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 957) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 959) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 960) h rfl rfl rfl (by omega) rfl fun u960 z960 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (810, 0), (811, z960), (812, u960)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u960 z960

theorem mul_b21 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u981 z981 : Nat, Go k d t a n 982 (m + 1) 2 { q with fl := u981 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (826, (1024 * (g % 8) + 67718)), (827, (512 * (g % 8) + 75910)), (830, 0), (831, z981), (832, u981)] F) :
    Go k d t a (n + 21) 961 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (810, 0), (811, z), (812, u)] (⟨(v + 1), (j + 1), 975, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 981, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 961) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 962) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 963) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 964) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 965) (ns := [(512 * (g % 8) + 75904), 4]) (w := (512 * (g % 8) + 75908)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 966) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 967) (ns := [(512 * (g % 8) + 75908), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 968) (ns := [(1024 * (g % 8) + 67712), 4]) (w := (1024 * (g % 8) + 67716)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 969) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 970) (ns := [(1024 * (g % 8) + 67716), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 971) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 972) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 974) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 975) (s := (g % 8)) (c := (v % 4)) (g := 2) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 976) (ns := [(1024 * (g % 8) + 67712), 6]) (w := (1024 * (g % 8) + 67718)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 977) (ns := [(512 * (g % 8) + 75904), 6]) (w := (512 * (g % 8) + 75910)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 979) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 980) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 981) h rfl rfl rfl (by omega) rfl fun u981 z981 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (826, (1024 * (g % 8) + 67718)), (827, (512 * (g % 8) + 75910)), (830, 0), (831, z981), (832, u981)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u981 z981

theorem mul_b20 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u981 z981 : Nat, Go k d t a n 982 (m + 1) 2 { q with fl := u981 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (826, (1024 * (g % 8) + 67718)), (827, (512 * (g % 8) + 75910)), (830, 0), (831, z981), (832, u981)] F) :
    Go k d t a (n + 11) 961 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (772, (1024 * (g % 8) + 67712)), (774, (512 * (g % 8) + 75904)), (810, 0), (811, z), (812, u)] (⟨(v + 1), (j + 1), 975, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 981, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 961) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 962) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 963) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 964) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 976) (ns := [(1024 * (g % 8) + 67712), 6]) (w := (1024 * (g % 8) + 67718)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 977) (ns := [(512 * (g % 8) + 75904), 6]) (w := (512 * (g % 8) + 75910)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 979) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 980) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 981) h rfl rfl rfl (by omega) rfl fun u981 z981 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (826, (1024 * (g % 8) + 67718)), (827, (512 * (g % 8) + 75910)), (830, 0), (831, z981), (832, u981)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u981 z981

theorem mul_b31 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u1000 z1000 : Nat, Go k d t a n 1001 (m + 1) 2 { q with fl := u1000 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z1000), (848, u1000)] F) :
    Go k d t a (n + 19) 982 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (826, (1024 * (g % 8) + 67718)), (827, (512 * (g % 8) + 75910)), (830, 0), (831, z), (832, u)] (⟨(v + 1), (j + 1), 994, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 995, m, .fence (.thread .release .cta), false⟩ :: ⟨(v + 1), (j + 1), 996, m, .fence (.restricted (.sharedCta false)), false⟩ :: ⟨(v + 1), (j + 1), 1000, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 982) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 983) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 984) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 985) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 986) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 987) (ns := [(512 * (g % 8) + 75910), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 988) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 989) (ns := [(1024 * (g % 8) + 67718), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 990) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 991) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 992) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 993) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 994) (s := (g % 8)) (c := (v % 4)) (g := 3) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.fence (pc := 995) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 996) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 997) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 998) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 999) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1000) h rfl rfl rfl (by omega) rfl fun u1000 z1000 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z1000), (848, u1000)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u1000 z1000

theorem mul_b30 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u1000 z1000 : Nat, Go k d t a n 1001 (m + 1) 2 { q with fl := u1000 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z1000), (848, u1000)] F) :
    Go k d t a (n + 11) 982 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (826, (1024 * (g % 8) + 67718)), (827, (512 * (g % 8) + 75910)), (830, 0), (831, z), (832, u)] (⟨(v + 1), (j + 1), 994, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 995, m, .fence (.thread .release .cta), false⟩ :: ⟨(v + 1), (j + 1), 996, m, .fence (.restricted (.sharedCta false)), false⟩ :: ⟨(v + 1), (j + 1), 1000, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 982) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 983) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 984) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 985) h rfl rfl rfl (by decide) ?_
  refine Go.fence (pc := 995) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 996) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 997) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 998) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 999) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1000) h rfl rfl rfl (by omega) rfl fun u1000 z1000 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z1000), (848, u1000)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u1000 z1000

theorem mul_c011 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1012 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 11) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [0, 1, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 1001) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1004) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1005) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1006) (ds := [0, 1, 3]) (o := (8 * (g % 8) + 64)) (u := 11) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1011) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c010 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 904 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)] F) :
    Go k d t a (n + 11) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [0, 1, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  rw [show ind (steps k - j = 1) = 0 from ind_zero (by omega)]
  refine Go.aluYes (pc := 1001) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1004) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1005) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1006) (ds := [0, 1, 3]) (o := (8 * (g % 8) + 64)) (u := 11) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1011) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c001 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1012 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 10) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [0, 1, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1001) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1004) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1011) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c000 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 904 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)] F) :
    Go k d t a (n + 10) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [0, 1, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  rw [show ind (steps k - j = 1) = 0 from ind_zero (by omega)]
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1001) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1004) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1011) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 11), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c211 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1012 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 11) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 1001) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1004) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1005) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1006) (ds := [1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 14) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1011) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c210 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 904 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)] F) :
    Go k d t a (n + 11) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  rw [show ind (steps k - j = 1) = 0 from ind_zero (by omega)]
  refine Go.aluYes (pc := 1001) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1004) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1005) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1006) (ds := [1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 14) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1011) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c201 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1012 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 10) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1001) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1004) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1011) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (740, x740), (748, x748), (754, x754), (758, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c200 (h : Setup k d) {x13 x24 x25 x216 x700 x715 x716 x721 x722 x723 x725 x740 x748 x754 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 904 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)] F) :
    Go k d t a (n + 10) 1001 m 2 q [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (726, ((g + 1) % 8)), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (760, (steps k - j)), (762, (ind (steps k - j = 1))), (765, (adr (rk k t.1) (8 * (g % 8)))), (846, 0), (847, z), (848, u)] (⟨(v + 1), (j + 1), 1006, m, .commit (emptyAt (g % 8)) [1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  rw [show ind (steps k - j = 1) = 0 from ind_zero (by omega)]
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1001) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1002) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1003) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1004) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1007) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 1008) (ns := [(steps k - j), 4294967295]) (w := (steps k - (j + 1))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 1010) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1011) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, 14), (216, x216), (700, x700), (705, 4611756662049540224), (710, 4611756662049548416), (715, x715), (716, x716), (717, 67712), (719, 75904), (721, x721), (722, x722), (723, x723), (725, x725), (727, ((g + 1) / 8 % 2)), (728, ((y + (j + 1)) % 2 ^ 32)), (740, x740), (748, x748), (751, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (754, x754), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j + 1 ≠ 0))), (760, (steps k - (j + 1))), (761, ((g + 1) % 8)), (762, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_d (h : Setup k d) {x13 x24 x25 x215 x216 x700 x705 x710 x715 x716 x717 x719 x721 x722 x723 x725 x726 x727 x740 x748 x758 : Nat} {v : Nat}
    (cont : ∀ u1015 z1015 : Nat, Go k d t a n 1016 (m + 1) 2 { q with fl := u1015 != 0 } [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, x725), (726, x726), (727, x727), (740, x740), (748, x748), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758), (853, 0), (855, z1015), (856, u1015)] F) :
    Go k d t a (n + 4) 1012 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, x725), (726, x726), (727, x727), (740, x740), (748, x748), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758)] (⟨(v + 1), (S + 1), 1015, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1012) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1013) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1014) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1015) h rfl rfl rfl (by omega) rfl fun u1015 z1015 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, x722), (723, x723), (725, x725), (726, x726), (727, x727), (740, x740), (748, x748), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758), (853, 0), (855, z1015), (856, u1015)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u1015 z1015

theorem mul_e01 (h : Setup k d) {x13 x25 x215 x700 x705 x710 x715 x716 x717 x719 x721 x726 x727 x740 x758 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1023 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 3), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 1016 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 3), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (740, x740), (748, ((v % 2) + 1)), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758), (853, 0), (855, z), (856, u)] (⟨(v + 1), (S + 1), 1022, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 1016) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1017) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1019) (ns := [x758]) (w := x758) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1020) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1021) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1022) (ds := [0, 1]) (o := (8 * (v % 4) + 240)) (u := 3) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (215, x215), (216, 3), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e00 (h : Setup k d) {x13 x25 x215 x700 x705 x710 x715 x716 x717 x719 x721 x726 x727 x740 x758 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1023 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 3), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 1016 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 3), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (740, x740), (748, ((v % 2) + 1)), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758), (853, 0), (855, z), (856, u)] (⟨(v + 1), (S + 1), 1022, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1016) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1017) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1019) (ns := [x758]) (w := x758) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1020) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (215, x215), (216, 3), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e21 (h : Setup k d) {x13 x25 x215 x700 x705 x710 x715 x716 x717 x719 x721 x726 x727 x740 x758 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 1023 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 12), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 1016 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 12), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (740, x740), (748, ((v % 2) + 1)), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758), (853, 0), (855, z), (856, u)] (⟨(v + 1), (S + 1), 1022, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 1016) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1017) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1019) (ns := [x758]) (w := x758) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1020) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1021) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 1022) (ds := [2, 3]) (o := (8 * (v % 4) + 240)) (u := 12) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (215, x215), (216, 12), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e20 (h : Setup k d) {x13 x25 x215 x700 x705 x710 x715 x716 x717 x719 x721 x726 x727 x740 x758 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 1023 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 12), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 1016 m 2 q [(13, x13), (24, 0), (25, x25), (215, x215), (216, 12), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (740, x740), (748, ((v % 2) + 1)), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, x758), (853, 0), (855, z), (856, u)] (⟨(v + 1), (S + 1), 1022, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 1016) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1017) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1018) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1019) (ns := [x758]) (w := x758) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1020) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (215, x215), (216, 12), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x758), (740, x740), (748, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t1 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x705 x710 x715 x716 x717 x719 x721 x726 x727 x728 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 862 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - (v + 1) / 4 % 2)), (723, ((v + 1) % 4)), (724, ((v + 1) % 2)), (725, ((v + 1) / 2 % 2)), (726, x726), (727, x727), (728, x728)] F) :
    Go k d t a (n + 11) 1023 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1023) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1024) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 1025) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1026) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1027) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1028) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1029) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1030) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1031) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1032) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 1033) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - (v + 1) / 4 % 2)), (723, ((v + 1) % 4)), (724, ((v + 1) % 2)), (725, ((v + 1) / 2 % 2)), (726, x726), (727, x727), (728, x728)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t0 (h : Setup k d) {x13 x24 x25 x215 x216 x700 x705 x710 x715 x716 x717 x719 x721 x726 x727 x728 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1034 m 2 q [(24, x24), (25, x25), (700, x700), (722, (1 - (v + 1) / 4 % 2)), (723, ((v + 1) % 4))] F) :
    Go k d t a (n + 11) 1023 m 2 q [(13, x13), (24, x24), (25, x25), (215, x215), (216, x216), (700, x700), (705, x705), (710, x710), (715, x715), (716, x716), (717, x717), (719, x719), (721, x721), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, x726), (727, x727), (728, x728), (740, (ind (more (a v) = true))), (748, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1023) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1024) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 1025) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1026) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1027) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1028) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1029) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1030) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1031) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1032) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 1033) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.sel (b' := [(24, x24), (25, x25), (700, x700), (722, (1 - (v + 1) / 4 % 2)), (723, ((v + 1) % 4))]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_end0 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 0) :
    Go k d t a 55 1034 m 2 q [(24, 0), (25, 1), (700, q.ptr), (722, (1 - V / 4 % 2)), (723, (V % 4))] (⟨(V + 1), 0, 1035, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1042, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1051, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1060, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1069, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1081, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1082, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1087, (m + 1), .arrive 1 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1089, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1034) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1035) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 1036) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1037) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1038) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1039) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1040) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1041) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1042) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1043) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1044) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1045) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1046) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1047) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1048) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1049) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1050) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1051) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1052) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1053) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1054) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1055) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1056) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1057) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1058) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1059) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1060) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1061) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1062) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1063) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1064) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1065) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1066) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1067) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1068) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1069) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1070) h rfl rfl ?_
  refine Go.alu (pc := 1075) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1076) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1077) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1078) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1080) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1081) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1082) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 1083) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1084) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1085) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1086) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1087) (r := 1) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v912 =>  ?_
  refine Go.alu (pc := 1088) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1089) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1090) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1874) h rfl rfl) (by omega)

theorem mul_end1 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 1) :
    Go k d t a 21 1034 m 2 q [(24, 1), (25, 0), (700, q.ptr), (722, (1 - V / 4 % 2)), (723, (V % 4))] (⟨(V + 1), 0, 1035, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1074, (m + 1), .arrive 0 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1081, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1082, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1089, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1034) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1035) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 1036) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1071) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1072) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1073) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1074) (r := 0) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v902 =>  ?_
  refine Go.alu (pc := 1075) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1076) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1077) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1078) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1080) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1081) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1082) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 1083) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1088) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1089) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1090) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1874) h rfl rfl) (by omega)

theorem mul_end2 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 2) :
    Go k d t a 55 1034 m 2 q [(24, 0), (25, 3), (700, q.ptr), (722, (1 - V / 4 % 2)), (723, (V % 4))] (⟨(V + 1), 0, 1035, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1042, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1051, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1060, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1069, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1081, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1082, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1087, (m + 1), .arrive 3 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1089, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1034) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1035) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 1036) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1037) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1038) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1039) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1040) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1041) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1042) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1043) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1044) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1045) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1046) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1047) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1048) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1049) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1050) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1051) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1052) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1053) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1054) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1055) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1056) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1057) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1058) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1059) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1060) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1061) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1062) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1063) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1064) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1065) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1066) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1067) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1068) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1069) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1070) h rfl rfl ?_
  refine Go.alu (pc := 1075) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1076) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1077) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1078) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1080) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1081) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1082) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 1083) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1084) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1085) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1086) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1087) (r := 3) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v912 =>  ?_
  refine Go.alu (pc := 1088) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1089) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1090) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1874) h rfl rfl) (by omega)

theorem mul_end3 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 3) :
    Go k d t a 21 1034 m 2 q [(24, 1), (25, 2), (700, q.ptr), (722, (1 - V / 4 % 2)), (723, (V % 4))] (⟨(V + 1), 0, 1035, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1074, (m + 1), .arrive 2 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1080, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1081, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1082, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1089, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 1034) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 1035) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 1036) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1071) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1072) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1073) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1074) (r := 2) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v902 =>  ?_
  refine Go.alu (pc := 1075) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1076) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1077) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1078) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1079) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1080) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1081) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1082) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 1083) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1088) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1089) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1090) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1874) h rfl rfl) (by omega)

end
end Lachesis.Gemm
