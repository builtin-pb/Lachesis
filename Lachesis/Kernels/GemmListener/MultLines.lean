import Kernels.GemmListener.MultBase

/-! # The multiplying warp, line by line

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem mul_in0 (h : Setup k d) (hr : rk k t.1 = 0)
    (cont : ∀ e796 : Nat, Go k d t a n 822 (m + 3) 2 { q with ptr := e796 } [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)] F) :
    Go k d t a (n + 41) 360 m 2 q [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (16, 0), (23, 0), (296, 1)] (⟨0, 0, 791, m, .alloc, false⟩ :: ⟨0, 0, 792, (m + 1), .wbar, false⟩ :: ⟨0, 0, 795, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 796, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 787) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 789) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 791) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 792) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 793) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 795) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 796) h rfl rfl rfl (by omega) ptrOpd fun e796 =>  ?_
  refine Go.alu (pc := 797) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 798) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 799) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 800) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 803) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 804) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (664, e796), (669, 4611756662049540224), (672, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 805) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 808) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 809) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 812) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 813) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 815) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e796

theorem mul_in1 (h : Setup k d) (hr : rk k t.1 = 1)
    (cont : ∀ e796 : Nat, Go k d t a n 822 (m + 3) 2 { q with ptr := e796 } [(13, (K k)), (24, 1), (25, 0), (197, 15), (198, 3), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)] F) :
    Go k d t a (n + 41) 360 m 2 q [(13, (K k)), (24, 1), (25, 0), (197, 15), (198, 3), (16, 0), (23, 1), (296, 1)] (⟨0, 0, 791, m, .alloc, false⟩ :: ⟨0, 0, 792, (m + 1), .wbar, false⟩ :: ⟨0, 0, 795, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 796, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 787) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 789) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 791) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 792) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 793) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 795) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 796) h rfl rfl rfl (by omega) ptrOpd fun e796 =>  ?_
  refine Go.alu (pc := 797) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 798) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 799) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 800) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 803) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 804) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (197, 15), (198, 3), (664, e796), (669, 4611756662049540224), (672, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 805) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 808) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 809) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 812) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 813) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 815) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 0), (197, 15), (198, 3), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e796

theorem mul_in2 (h : Setup k d) (hr : rk k t.1 = 2)
    (cont : ∀ e796 : Nat, Go k d t a n 822 (m + 3) 2 { q with ptr := e796 } [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)] F) :
    Go k d t a (n + 41) 360 m 2 q [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (16, 0), (23, 2), (296, 1)] (⟨0, 0, 791, m, .alloc, false⟩ :: ⟨0, 0, 792, (m + 1), .wbar, false⟩ :: ⟨0, 0, 795, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 796, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [2, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 787) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 789) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 791) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 792) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 793) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 795) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 796) h rfl rfl rfl (by omega) ptrOpd fun e796 =>  ?_
  refine Go.alu (pc := 797) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 798) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 799) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 800) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 803) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 804) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (664, e796), (669, 4611756662049540224), (672, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 805) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 808) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 809) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 812) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 813) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 815) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e796

theorem mul_in3 (h : Setup k d) (hr : rk k t.1 = 3)
    (cont : ∀ e796 : Nat, Go k d t a n 822 (m + 3) 2 { q with ptr := e796 } [(13, (K k)), (24, 1), (25, 2), (197, 15), (198, 12), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)] F) :
    Go k d t a (n + 41) 360 m 2 q [(13, (K k)), (24, 1), (25, 2), (197, 15), (198, 12), (16, 0), (23, 3), (296, 1)] (⟨0, 0, 791, m, .alloc, false⟩ :: ⟨0, 0, 792, (m + 1), .wbar, false⟩ :: ⟨0, 0, 795, (m + 2), .barArr 6 160, false⟩ :: ⟨0, 0, 796, (m + 3), .ptr, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 689) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 787) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 788) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 789) (ns := [(adr (rk k t.1) 0), 384]) (w := (adr (rk k t.1) 384)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 790) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alloc (pc := 791) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl ?_
  refine Go.wbar (pc := 792) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 793) (ns := [6]) (w := 6) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 794) (ns := [160]) (w := 160) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.barArr (pc := 795) (id := 6) (c := 160) h rfl rfl rfl (by omega) rfl rfl rfl (by decide) ?_
  refine Go.ptr (pc := 796) h rfl rfl rfl (by omega) ptrOpd fun e796 =>  ?_
  refine Go.alu (pc := 797) (ns := [(adr (rk k t.1) 0), 33792]) (w := (adr (rk k t.1) 33792)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 798) (ns := [(adr (rk k t.1) 33792), 4]) (w := (((rk k t.1) * 2 ^ 20 + 2176))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 799) (ns := [(((rk k t.1) * 2 ^ 20 + 2176)), 16320]) (w := 2176) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.alu (pc := 800) (ns := [2176]) (w := 2176) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 801) (ns := [2176, 4611756662049538048]) (w := 4611756662049540224) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 802) (ns := [(adr (rk k t.1) 0), 164864]) (w := (adr (rk k t.1) 164864)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 803) (ns := [(adr (rk k t.1) 164864), 4]) (w := (((rk k t.1) * 2 ^ 20 + 10368))) h rfl rfl rfl rfl rfl (sShr (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 804) (ns := [(((rk k t.1) * 2 ^ 20 + 10368)), 16320]) (w := 10368) h rfl rfl rfl rfl rfl (stageBase (by omega) (by decide) (by decide)) ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (197, 15), (198, 12), (664, e796), (669, 4611756662049540224), (672, 10368)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 805) (ns := [10368]) (w := 10368) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 806) (ns := [10368, 4611756662049538048]) (w := 4611756662049548416) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 807) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 808) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 809) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 810) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 811) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.unpack (pc := 812) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.unpack (pc := 813) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 814) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 815) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 816) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 817) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 818) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 819) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 820) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 821) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (25, 2), (197, 15), (198, 12), (664, e796), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, 1), (686, 0), (687, 0), (688, 0), (689, 0), (690, 0), (691, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont e796

theorem mul_read11 (h : Setup k d) {x25 x197 x198 x669 x674 x680 x682 x689 x690 : Nat} {v y : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 862 m 2 q [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (690, x690), (691, (y % 2 ^ 32)), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1)), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32)), (722, 0), (723, x689)] F) :
    Go k d t a (n + 40) 822 m 2 q [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, (y % 2 ^ 32))] (⟨(v + 1), 0, 828, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 831, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 840, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 841, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 845, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 856, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 822) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 823) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 824) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 827) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 828) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 831) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 832) h rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 834) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 835) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 836) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 837) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 838) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 839) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 840) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 841) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 844) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 845) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v710 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, (y % 2 ^ 32)), (692, 0), (703, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 846) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 847) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 849) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 852) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 853) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 854) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 855) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 856) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 857) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 858) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 860) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [x689]) (w := x689) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (690, x690), (691, (y % 2 ^ 32)), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1)), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32)), (722, 0), (723, x689)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read10 (h : Setup k d) {x13 x25 x197 x198 x664 x669 x674 x680 x682 x684 x685 x686 x689 x690 x691 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 977 m 2 q [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 822 m 2 q [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691)] (⟨(v + 1), 0, 828, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 831, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 840, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 841, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 845, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 822) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 823) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 824) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 827) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 828) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 831) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 832) h rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.overNot (pc := 834) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 835) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 836) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 837) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 838) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 839) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 840) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 841) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 844) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 845) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v710 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (692, 1), (703, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 846) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 847) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read01 (h : Setup k d) {x25 x197 x198 x669 x674 x680 x682 x689 x690 : Nat} {v y : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 862 m 2 q [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (690, x690), (691, (y % 2 ^ 32)), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1)), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32)), (722, 0), (723, x689)] F) :
    Go k d t a (n + 40) 822 m 2 q [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, (y % 2 ^ 32))] (⟨(v + 1), 0, 828, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 831, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 840, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 841, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 845, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), 0, 856, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 822) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 823) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 824) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 827) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 828) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 831) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 832) h rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 834) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 835) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 836) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 837) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 838) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 839) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 840) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 841) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 844) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 845) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v710 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, (y % 2 ^ 32)), (692, 0), (703, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 846) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.past (pc := 847) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 848) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 849) (ns := [(v % 4), 7]) (w := (128 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 128) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 850) (ns := [(128 * (v % 4)), q.ptr]) (w := (((q.ptr + 128 * (v % 4)) % 2 ^ 32))) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 851) (ns := [(v % 4), 3]) (w := (8 * (v % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 852) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 853) (ns := [(adr (rk k t.1) 0), (8 * (v % 4))]) (w := (adr (rk k t.1) (8 * (v % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 854) (ns := [(adr (rk k t.1) (8 * (v % 4))), 272]) (w := (adr (rk k t.1) (8 * (v % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 855) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 856) (r := (rk k t.1)) (o := (8 * (v % 4) + 272)) (u := (1 - v / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 857) (ns := [(y % 2 ^ 32)]) (w := (y % 2 ^ 32)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 858) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 859) (ns := [(steps k), (y % 2 ^ 32)]) (w := ((y + steps k) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 860) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 861) (ns := [x689]) (w := x689) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (25, x25), (197, x197), (198, x198), (664, q.ptr), (669, x669), (674, x674), (680, x680), (682, x682), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (690, x690), (691, (y % 2 ^ 32)), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1)), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32)), (722, 0), (723, x689)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_read00 (h : Setup k d) {x13 x25 x197 x198 x664 x669 x674 x680 x682 x684 x685 x686 x689 x690 x691 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 977 m 2 q [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1))] F) :
    Go k d t a (n + 26) 822 m 2 q [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691)] (⟨(v + 1), 0, 828, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), 0, 831, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), 0, 840, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), 0, 841, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), 0, 845, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 822) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 823) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 824) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 825) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 826) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 827) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 828) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 829) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 830) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 831) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 832) h rfl rfl rfl ?_
  refine Go.alu (pc := 833) (ns := [1, 0, (ind (more (a v) = true))]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.movNot (pc := 834) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 835) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 836) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 837) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 838) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 839) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 840) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 841) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 842) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 843) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 844) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 845) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v710 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (687, (v % 2)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (692, 1), (703, (ind (more (a v) = true)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 846) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.taken (pc := 847) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_a (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 : Nat} {v y j g : Nat} (hj : j < steps k)
    (cont : ∀ u882 z882 : Nat, Go k d t a n 883 (m + 1) 2 { q with fl := u882 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (737, 0), (739, z882), (740, u882)] F) :
    Go k d t a (n + 21) 862 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (690, (g / 8 % 2)), (691, ((y + j) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (723, (g % 8))] (⟨(v + 1), (j + 1), 866, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 867, m, .fence (.restricted (.sharedCluster false)), false⟩ :: ⟨(v + 1), (j + 1), 868, m, .fence .tcAfter, false⟩ :: ⟨(v + 1), (j + 1), 882, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 862) (ns := [(g % 8), 3]) (w := (8 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 863) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 864) (ns := [(adr (rk k t.1) 0), (8 * (g % 8))]) (w := (adr (rk k t.1) (8 * (g % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 865) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 866) (r := (rk k t.1)) (o := (8 * (g % 8))) (u := (g / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 867) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 868) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 869) (ns := [(g % 8), 1]) (w := ((g % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 870) (ns := [((y + j) % 2 ^ 32), 1]) (w := ((y + (j + 1)) % 2 ^ 32)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 871) (ns := [((g % 8) + 1), 8]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 872) (ns := [0, ((g % 8) + 1), (ind (g % 8 = 7))]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 873) (ns := [1, 0, (ind (g % 8 = 7))]) (w := (ind (g % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 874) (ns := [(g / 8 % 2), (ind (g % 8 = 7))]) (w := ((g + 1) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 875) (ns := [(g % 8), 10]) (w := (1024 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 1024) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 876) (ns := [(1024 * (g % 8)), 67712]) (w := (1024 * (g % 8) + 67712)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 877) (ns := [(g % 8), 9]) (w := (512 * (g % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 512) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 878) (ns := [(512 * (g % 8)), 75904]) (w := (512 * (g % 8) + 75904)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 879) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 880) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 881) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 882) h rfl rfl rfl (by omega) rfl fun u882 z882 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (737, 0), (739, z882), (740, u882)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u882 z882

theorem mul_b01 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u898 z898 : Nat, Go k d t a n 899 (m + 1) 2 { q with fl := u898 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (752, 0), (754, z898), (755, u898)] F) :
    Go k d t a (n + 16) 883 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (737, 0), (739, z), (740, u)] (⟨(v + 1), (j + 1), 894, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 898, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 883) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 884) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 885) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 886) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 887) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 888) (ns := [(512 * (g % 8) + 75904), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 889) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 890) (ns := [(1024 * (g % 8) + 67712), 1073758272]) (w := (prodOf (g % 8) 0 (v % 4) (decide (j ≠ 0))).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 891) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 892) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 893) (ns := [(ind (j ≠ 0)), 0]) (w := (ind (j ≠ 0))) h rfl rfl rfl rfl rfl indNe0 ?_
  refine Go.mma (pc := 894) (s := (g % 8)) (c := (v % 4)) (g := 0) (acc := (decide (j ≠ 0))) (e := (ind (j ≠ 0))) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl (by simp [ind]) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) h rfl rfl rfl (by omega) rfl fun u898 z898 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (752, 0), (754, z898), (755, u898)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u898 z898

theorem mul_b00 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u898 z898 : Nat, Go k d t a n 899 (m + 1) 2 { q with fl := u898 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (752, 0), (754, z898), (755, u898)] F) :
    Go k d t a (n + 9) 883 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (737, 0), (739, z), (740, u)] (⟨(v + 1), (j + 1), 894, m, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩ :: ⟨(v + 1), (j + 1), 898, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 883) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 884) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 885) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 886) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 895) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 896) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 897) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 898) h rfl rfl rfl (by omega) rfl fun u898 z898 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (752, 0), (754, z898), (755, u898)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u898 z898

theorem mul_b11 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u917 z917 : Nat, Go k d t a n 918 (m + 1) 2 { q with fl := u917 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (771, 0), (772, z917), (773, u917)] F) :
    Go k d t a (n + 19) 899 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (752, 0), (754, z), (755, u)] (⟨(v + 1), (j + 1), 913, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 917, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 899) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 900) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 902) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 903) (ns := [(512 * (g % 8) + 75904), 2]) (w := (512 * (g % 8) + 75906)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 904) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 905) (ns := [(512 * (g % 8) + 75906), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 906) (ns := [(1024 * (g % 8) + 67712), 2]) (w := (1024 * (g % 8) + 67714)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 907) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 908) (ns := [(1024 * (g % 8) + 67714), 1073758272]) (w := (prodOf (g % 8) 1 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 909) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 910) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 911) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 912) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 913) (s := (g % 8)) (c := (v % 4)) (g := 1) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 914) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 915) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 916) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 917) h rfl rfl rfl (by omega) rfl fun u917 z917 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (771, 0), (772, z917), (773, u917)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u917 z917

theorem mul_b10 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u917 z917 : Nat, Go k d t a n 918 (m + 1) 2 { q with fl := u917 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (771, 0), (772, z917), (773, u917)] F) :
    Go k d t a (n + 9) 899 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (752, 0), (754, z), (755, u)] (⟨(v + 1), (j + 1), 913, m, .mma (g % 8) (v % 4) true 1, true⟩ :: ⟨(v + 1), (j + 1), 917, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 899) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 900) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 901) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 902) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 914) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 915) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 916) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 917) h rfl rfl rfl (by omega) rfl fun u917 z917 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (771, 0), (772, z917), (773, u917)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u917 z917

theorem mul_b21 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u938 z938 : Nat, Go k d t a n 939 (m + 1) 2 { q with fl := u938 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (787, (1024 * (g % 8) + 67718)), (788, (512 * (g % 8) + 75910)), (791, 0), (792, z938), (793, u938)] F) :
    Go k d t a (n + 21) 918 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (771, 0), (772, z), (773, u)] (⟨(v + 1), (j + 1), 932, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 938, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 918) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 919) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 920) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 921) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 922) (ns := [(512 * (g % 8) + 75904), 4]) (w := (512 * (g % 8) + 75908)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 923) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 924) (ns := [(512 * (g % 8) + 75908), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 925) (ns := [(1024 * (g % 8) + 67712), 4]) (w := (1024 * (g % 8) + 67716)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.unpack (pc := 926) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 927) (ns := [(1024 * (g % 8) + 67716), 1073758272]) (w := (prodOf (g % 8) 2 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 928) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 929) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 930) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 931) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 932) (s := (g % 8)) (c := (v % 4)) (g := 2) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 933) (ns := [(1024 * (g % 8) + 67712), 6]) (w := (1024 * (g % 8) + 67718)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 934) (ns := [(512 * (g % 8) + 75904), 6]) (w := (512 * (g % 8) + 75910)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 935) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 936) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 937) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 938) h rfl rfl rfl (by omega) rfl fun u938 z938 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (787, (1024 * (g % 8) + 67718)), (788, (512 * (g % 8) + 75910)), (791, 0), (792, z938), (793, u938)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u938 z938

theorem mul_b20 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u938 z938 : Nat, Go k d t a n 939 (m + 1) 2 { q with fl := u938 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (787, (1024 * (g % 8) + 67718)), (788, (512 * (g % 8) + 75910)), (791, 0), (792, z938), (793, u938)] F) :
    Go k d t a (n + 11) 918 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (733, (1024 * (g % 8) + 67712)), (735, (512 * (g % 8) + 75904)), (771, 0), (772, z), (773, u)] (⟨(v + 1), (j + 1), 932, m, .mma (g % 8) (v % 4) true 2, true⟩ :: ⟨(v + 1), (j + 1), 938, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 918) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 919) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 920) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 921) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 933) (ns := [(1024 * (g % 8) + 67712), 6]) (w := (1024 * (g % 8) + 67718)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 934) (ns := [(512 * (g % 8) + 75904), 6]) (w := (512 * (g % 8) + 75910)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 935) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 936) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 937) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 938) h rfl rfl rfl (by omega) rfl fun u938 z938 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (787, (1024 * (g % 8) + 67718)), (788, (512 * (g % 8) + 75910)), (791, 0), (792, z938), (793, u938)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u938 z938

theorem mul_b31 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : ∀ u955 z955 : Nat, Go k d t a n 956 (m + 1) 2 { q with fl := u955 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z955), (809, u955)] F) :
    Go k d t a (n + 17) 939 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (787, (1024 * (g % 8) + 67718)), (788, (512 * (g % 8) + 75910)), (791, 0), (792, z), (793, u)] (⟨(v + 1), (j + 1), 951, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 955, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 939) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 940) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 941) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 942) h rfl rfl rfl rfl ?_
  refine Go.unpack (pc := 943) (v := 4611756662049548416) h rfl rfl rfl ?_
  refine Go.alu (pc := 944) (ns := [(512 * (g % 8) + 75910), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).b) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.unpack (pc := 945) (v := 4611756662049540224) h rfl rfl rfl ?_
  refine Go.alu (pc := 946) (ns := [(1024 * (g % 8) + 67718), 1073758272]) (w := (prodOf (g % 8) 3 (v % 4) true).a) h rfl rfl rfl rfl rfl (packD (by omega) (by dsimp only [prodOf, hiDesc]; omega)) ?_
  refine Go.alu (pc := 947) (ns := [270532624]) (w := 270532624) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 948) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 949) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 950) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mma (pc := 951) (s := (g % 8)) (c := (v % 4)) (g := 3) (acc := true) (e := 1) h rfl rfl rfl (by omega) (fun _ => hq) rfl rfl rfl rfl rfl rfl (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl ?_
  refine Go.alu (pc := 952) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 953) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 954) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 955) h rfl rfl rfl (by omega) rfl fun u955 z955 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z955), (809, u955)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u955 z955

theorem mul_b30 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g : Nat} (hj : j < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : ∀ u955 z955 : Nat, Go k d t a n 956 (m + 1) 2 { q with fl := u955 != 0 } [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z955), (809, u955)] F) :
    Go k d t a (n + 9) 939 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (787, (1024 * (g % 8) + 67718)), (788, (512 * (g % 8) + 75910)), (791, 0), (792, z), (793, u)] (⟨(v + 1), (j + 1), 951, m, .mma (g % 8) (v % 4) true 3, true⟩ :: ⟨(v + 1), (j + 1), 955, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 939) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 940) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 941) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 942) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 952) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 953) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 954) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 955) h rfl rfl rfl (by omega) rfl fun u955 z955 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z955), (809, u955)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u955 z955

theorem mul_c11 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 966 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (703, x703), (711, x711), (717, x717), (721, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 10) 956 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z), (809, u)] (⟨(v + 1), (j + 1), 961, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 956) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 957) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 959) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 961) (ds := [0, 1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 15) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 962) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 963) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 964) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 965) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (703, x703), (711, x711), (717, x717), (721, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c10 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 862 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j + 1 ≠ 0))), (723, ((g + 1) % 8))] F) :
    Go k d t a (n + 10) 956 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z), (809, u)] (⟨(v + 1), (j + 1), 961, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 956) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 957) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 959) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 960) (ns := [(adr (rk k t.1) (8 * (g % 8))), 64]) (w := (adr (rk k t.1) (8 * (g % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 961) (ds := [0, 1, 2, 3]) (o := (8 * (g % 8) + 64)) (u := 15) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.alu (pc := 962) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 963) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 964) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 965) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j + 1 ≠ 0))), (723, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c01 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g u z : Nat} (hj : j + 1 = steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 966 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (703, x703), (711, x711), (717, x717), (721, ((y + steps k) % 2 ^ 32))] F) :
    Go k d t a (n + 9) 956 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z), (809, u)] (⟨(v + 1), (j + 1), 961, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 956) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 957) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 959) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 962) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.alu (pc := 963) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 964) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 965) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (703, x703), (711, x711), (717, x717), (721, ((y + steps k) % 2 ^ 32))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_c00 (h : Setup k d) {x13 x24 x25 x198 x664 x684 x685 x686 x688 x703 x711 x717 : Nat} {v y j g u z : Nat} (hj : j + 1 < steps k) (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 862 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j + 1 ≠ 0))), (723, ((g + 1) % 8))] F) :
    Go k d t a (n + 9) 956 m 2 q [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (689, ((g + 1) % 8)), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (726, (adr (rk k t.1) (8 * (g % 8)))), (807, 0), (808, z), (809, u)] (⟨(v + 1), (j + 1), 961, m, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 956) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 957) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 958) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 959) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 962) (ns := [((y + (j + 1)) % 2 ^ 32), ((y + steps k) % 2 ^ 32)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 963) (ns := [1]) (w := (ind (j + 1 ≠ 0))) h rfl rfl rfl rfl rfl ((a_mov ..).trans (ind_one (by omega)).symm) ?_
  refine Go.alu (pc := 964) (ns := [((g + 1) % 8)]) (w := ((g + 1) % 8)) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 965) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, 15), (198, x198), (664, x664), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, x684), (685, x685), (686, x686), (688, x688), (690, ((g + 1) / 8 % 2)), (691, ((y + (j + 1)) % 2 ^ 32)), (703, x703), (711, x711), (714, (((q.ptr + 128 * (v % 4)) % 2 ^ 32))), (717, x717), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j + 1 ≠ 0))), (723, ((g + 1) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_d (h : Setup k d) {x13 x24 x25 x197 x198 x664 x669 x674 x680 x682 x684 x685 x686 x688 x689 x690 x703 x711 x721 : Nat} {v : Nat}
    (cont : ∀ u969 z969 : Nat, Go k d t a n 970 (m + 1) 2 { q with fl := u969 != 0 } [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, x688), (689, x689), (690, x690), (703, x703), (711, x711), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721), (815, 0), (816, z969), (817, u969)] F) :
    Go k d t a (n + 4) 966 m 2 q [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, x688), (689, x689), (690, x690), (703, x703), (711, x711), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721)] (⟨(v + 1), (S + 1), 969, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 966) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 967) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 968) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 969) h rfl rfl rfl (by omega) rfl fun u969 z969 =>  ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, x685), (686, x686), (688, x688), (689, x689), (690, x690), (703, x703), (711, x711), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721), (815, 0), (816, z969), (817, u969)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u969 z969

theorem mul_e01 (h : Setup k d) {x13 x25 x197 x664 x669 x674 x680 x682 x684 x689 x690 x703 x721 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 977 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 3), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 970 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 3), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (703, x703), (711, ((v % 2) + 1)), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721), (815, 0), (816, z), (817, u)] (⟨(v + 1), (S + 1), 976, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 970) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 971) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 972) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [x721]) (w := x721) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 974) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 975) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 976) (ds := [0, 1]) (o := (8 * (v % 4) + 240)) (u := 3) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (197, x197), (198, 3), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e00 (h : Setup k d) {x13 x25 x197 x664 x669 x674 x680 x682 x684 x689 x690 x703 x721 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 977 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 3), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 970 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 3), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (703, x703), (711, ((v % 2) + 1)), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721), (815, 0), (816, z), (817, u)] (⟨(v + 1), (S + 1), 976, m, .commit (tfullAt (v % 4)) [0, 1], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 970) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 971) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 972) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [x721]) (w := x721) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 974) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (197, x197), (198, 3), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e21 (h : Setup k d) {x13 x25 x197 x664 x669 x674 x680 x682 x684 x689 x690 x703 x721 : Nat} {v u z : Nat} (hf : u ≠ 0) (hq : q.fl = true)
    (cont : Go k d t a n 977 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 12), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))] F) :
    Go k d t a (n + 7) 970 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 12), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (703, x703), (711, ((v % 2) + 1)), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721), (815, 0), (816, z), (817, u)] (⟨(v + 1), (S + 1), 976, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.aluYes (pc := 970) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 971) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 972) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [x721]) (w := x721) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 974) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 975) (ns := [(adr (rk k t.1) (8 * (v % 4))), 240]) (w := (adr (rk k t.1) (8 * (v % 4) + 240))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.commit (pc := 976) (ds := [2, 3]) (o := (8 * (v % 4) + 240)) (u := 12) h rfl rfl rfl (by omega) (fun _ => hq) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) (by unfold smBytes; omega) (by simp only [emptyAt, tfullAt] <;> omega) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (197, x197), (198, 12), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_e20 (h : Setup k d) {x13 x25 x197 x664 x669 x674 x680 x682 x684 x689 x690 x703 x721 : Nat} {v u z : Nat} (hf : u = 0) (hq : q.fl = false)
    (cont : Go k d t a n 977 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 12), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))] F) :
    Go k d t a (n + 6) 970 m 2 q [(13, x13), (24, 0), (25, x25), (197, x197), (198, 12), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (703, x703), (711, ((v % 2) + 1)), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, x721), (815, 0), (816, z), (817, u)] (⟨(v + 1), (S + 1), 976, m, .commit (tfullAt (v % 4)) [2, 3], true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.leave rfl hq ?_
  refine Go.past (pc := 970) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 971) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 972) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 973) (ns := [x721]) (w := x721) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 974) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (25, x25), (197, x197), (198, 12), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x721), (703, x703), (711, ((v % 2) + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t1 (h : Setup k d) {x13 x24 x25 x197 x198 x664 x669 x674 x680 x682 x684 x689 x690 x691 : Nat} {v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 822 m 2 q [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - (v + 1) / 4 % 2)), (686, ((v + 1) % 4)), (687, ((v + 1) % 2)), (688, ((v + 1) / 2 % 2)), (689, x689), (690, x690), (691, x691)] F) :
    Go k d t a (n + 11) 977 m 2 q [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 977) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 979) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 980) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 981) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 982) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 983) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 984) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 985) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 986) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.taken (pc := 987) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - (v + 1) / 4 % 2)), (686, ((v + 1) % 4)), (687, ((v + 1) % 2)), (688, ((v + 1) / 2 % 2)), (689, x689), (690, x690), (691, x691)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_t0 (h : Setup k d) {x13 x24 x25 x197 x198 x664 x669 x674 x680 x682 x684 x689 x690 x691 : Nat} {v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 988 m 2 q [(24, x24), (25, x25), (664, x664), (685, (1 - (v + 1) / 4 % 2)), (686, ((v + 1) % 4))] F) :
    Go k d t a (n + 11) 977 m 2 q [(13, x13), (24, x24), (25, x25), (197, x197), (198, x198), (664, x664), (669, x669), (674, x674), (680, x680), (682, x682), (684, x684), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, x689), (690, x690), (691, x691), (703, (ind (more (a v) = true))), (711, ((v % 2) + 1))] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 977) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 978) (ns := [(ind (more (a v) = true)), 1]) (w := (ind (more (a v) = true))) h rfl rfl rfl rfl rfl indEq1 ?_
  refine Go.alu (pc := 979) (ns := [(v % 4), 1]) (w := ((v % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 980) (ns := [((v % 4) + 1), 4]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 981) (ns := [0, ((v % 4) + 1), (ind (v % 4 = 3))]) (w := ((v + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 982) (ns := [1, 0, (ind (v % 4 = 3))]) (w := (ind (v % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 983) (ns := [(1 - v / 4 % 2), (ind (v % 4 = 3))]) (w := (1 - (v + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 984) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 985) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 986) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.past (pc := 987) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.sel (b' := [(24, x24), (25, x25), (664, x664), (685, (1 - (v + 1) / 4 % 2)), (686, ((v + 1) % 4))]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem mul_end0 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 0) :
    Go k d t a 55 988 m 2 q [(24, 0), (25, 1), (664, q.ptr), (685, (1 - V / 4 % 2)), (686, (V % 4))] (⟨(V + 1), 0, 989, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 996, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1005, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1014, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1023, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1034, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1035, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1036, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1041, (m + 1), .arrive 1 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1043, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 988) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 989) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 990) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 991) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 992) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 993) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 994) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 995) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 996) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 997) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1000) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1001) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1002) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1003) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1004) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1005) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1006) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1007) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1010) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1011) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1012) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1013) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1014) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1015) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1016) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1018) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1019) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1020) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1021) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1023) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1024) h rfl rfl ?_
  refine Go.alu (pc := 1029) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1030) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1031) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1032) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1033) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1034) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1035) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1036) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 1037) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1038) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1039) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1040) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1041) (r := 1) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v873 =>  ?_
  refine Go.alu (pc := 1042) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1043) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1044) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1950) h rfl rfl) (by omega)

theorem mul_end1 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 1) :
    Go k d t a 21 988 m 2 q [(24, 1), (25, 0), (664, q.ptr), (685, (1 - V / 4 % 2)), (686, (V % 4))] (⟨(V + 1), 0, 989, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1028, (m + 1), .arrive 0 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1034, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1035, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1036, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1043, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 988) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 989) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 990) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1025) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1026) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1027) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1028) (r := 0) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v863 =>  ?_
  refine Go.alu (pc := 1029) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1030) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1031) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1032) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1033) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1034) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1035) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1036) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 1037) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1042) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1043) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1044) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1950) h rfl rfl) (by omega)

theorem mul_end2 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 2) :
    Go k d t a 55 988 m 2 q [(24, 0), (25, 3), (664, q.ptr), (685, (1 - V / 4 % 2)), (686, (V % 4))] (⟨(V + 1), 0, 989, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 996, (m + 1), .wait (temptyAt ((V + 0) % 4)) (odd ((V + 0) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1005, (m + 1), .wait (temptyAt ((V + 1) % 4)) (odd ((V + 1) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1014, (m + 1), .wait (temptyAt ((V + 2) % 4)) (odd ((V + 2) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1023, (m + 1), .wait (temptyAt ((V + 3) % 4)) (odd ((V + 3) / 4)) .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1034, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1035, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1036, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1041, (m + 1), .arrive 3 doneAt 0 .relaxed .cluster, false⟩ :: ⟨(V + 1), 0, 1043, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 988) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 989) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.past (pc := 990) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 991) (ns := [(V % 4), 3]) (w := (8 * (V % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 992) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 993) (ns := [(adr (rk k t.1) 0), (8 * (V % 4))]) (w := (adr (rk k t.1) (8 * (V % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 994) (ns := [(adr (rk k t.1) (8 * (V % 4))), 272]) (w := (adr (rk k t.1) (8 * (V % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 995) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 996) (r := (rk k t.1)) (o := (8 * (V % 4) + 272)) (u := (1 - V / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 997) (ns := [(V % 4), 1]) (w := ((V % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 998) (ns := [((V % 4) + 1), 4]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 999) (ns := [0, ((V % 4) + 1), (ind ((V + 0) % 4 = 3))]) (w := ((V + 1) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1000) (ns := [1, 0, (ind ((V + 0) % 4 = 3))]) (w := (ind ((V + 0) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1001) (ns := [(1 - V / 4 % 2), (ind ((V + 0) % 4 = 3))]) (w := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1002) (ns := [((V + 1) % 4), 3]) (w := (8 * ((V + 1) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1003) (ns := [(adr (rk k t.1) 0), (8 * ((V + 1) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1004) (ns := [(adr (rk k t.1) (8 * ((V + 1) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 1) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1005) (r := (rk k t.1)) (o := (8 * ((V + 1) % 4) + 272)) (u := (1 - (V + 1) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1006) (ns := [((V + 1) % 4), 1]) (w := (((V + 1) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1007) (ns := [(((V + 1) % 4) + 1), 4]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1008) (ns := [0, (((V + 1) % 4) + 1), (ind ((V + 1) % 4 = 3))]) (w := ((V + 2) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1009) (ns := [1, 0, (ind ((V + 1) % 4 = 3))]) (w := (ind ((V + 1) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1010) (ns := [(1 - (V + 1) / 4 % 2), (ind ((V + 1) % 4 = 3))]) (w := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1011) (ns := [((V + 2) % 4), 3]) (w := (8 * ((V + 2) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1012) (ns := [(adr (rk k t.1) 0), (8 * ((V + 2) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1013) (ns := [(adr (rk k t.1) (8 * ((V + 2) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 2) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1014) (r := (rk k t.1)) (o := (8 * ((V + 2) % 4) + 272)) (u := (1 - (V + 2) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1015) (ns := [((V + 2) % 4), 1]) (w := (((V + 2) % 4) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1016) (ns := [(((V + 2) % 4) + 1), 4]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1017) (ns := [0, (((V + 2) % 4) + 1), (ind ((V + 2) % 4 = 3))]) (w := ((V + 3) % 4)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1018) (ns := [1, 0, (ind ((V + 2) % 4 = 3))]) (w := (ind ((V + 2) % 4 = 3))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1019) (ns := [(1 - (V + 2) / 4 % 2), (ind ((V + 2) % 4 = 3))]) (w := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1020) (ns := [((V + 3) % 4), 3]) (w := (8 * ((V + 3) % 4))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1021) (ns := [(adr (rk k t.1) 0), (8 * ((V + 3) % 4))]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1022) (ns := [(adr (rk k t.1) (8 * ((V + 3) % 4))), 272]) (w := (adr (rk k t.1) (8 * ((V + 3) % 4) + 272))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.wait (pc := 1023) (r := (rk k t.1)) (o := (8 * ((V + 3) % 4) + 272)) (u := (1 - (V + 3) / 4 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.jump (pc := 1024) h rfl rfl ?_
  refine Go.alu (pc := 1029) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1030) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1031) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1032) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1033) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1034) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1035) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1036) h rfl rfl rfl (by omega) nofun ?_
  refine Go.past (pc := 1037) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1038) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1039) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1040) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1041) (r := 3) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v873 =>  ?_
  refine Go.alu (pc := 1042) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1043) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1044) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1950) h rfl rfl) (by omega)

theorem mul_end3 (h : Setup k d) {V : Nat} (hr : rk k t.1 = 3) :
    Go k d t a 21 988 m 2 q [(24, 1), (25, 2), (664, q.ptr), (685, (1 - V / 4 % 2)), (686, (V % 4))] (⟨(V + 1), 0, 989, m, .relinquish, false⟩ :: ⟨(V + 1), 0, 1028, (m + 1), .arrive 2 doneAt 0 .release .cluster, false⟩ :: ⟨(V + 1), 0, 1034, (m + 1), .wait doneAt (odd 1) .acquire .cluster, false⟩ :: ⟨(V + 1), 0, 1035, (m + 1), .fence .tcAfter, false⟩ :: ⟨(V + 1), 0, 1036, (m + 1), .fence .tcBefore, false⟩ :: ⟨(V + 1), 0, 1043, (m + 1), .dealloc, false⟩ :: []) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu (pc := 988) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.relinquish (pc := 989) h rfl rfl rfl (by omega) (Nat.succ_pos _) ?_
  refine Go.taken (pc := 990) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1025) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1026) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.mapa (pc := 1027) (r := (rk k t.1)) (o := 336) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1028) (r := 2) (o := 336) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v863 =>  ?_
  refine Go.alu (pc := 1029) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1030) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1031) (ns := [(adr (rk k t.1) 0), 336]) (w := (adr (rk k t.1) 336)) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1032) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1033) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1034) (r := (rk k t.1)) (o := 336) (u := 0) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1035) h rfl rfl rfl (by omega) nofun ?_
  refine Go.fence (pc := 1036) h rfl rfl rfl (by omega) nofun ?_
  refine Go.taken (pc := 1037) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1042) (ns := [512]) (w := 512) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.dealloc (pc := 1043) h rfl rfl rfl (by omega) (Nat.succ_pos _) rfl rfl fun q' =>  ?_
  refine Go.jump (pc := 1044) h rfl rfl ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1950) h rfl rfl) (by omega)

end
end Lachesis.GemmListener
