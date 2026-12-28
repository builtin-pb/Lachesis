import Kernels.GemmListener.OpenBase

/-! # The listening warp, line by line

Written by `scripts/listening.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at a square's head. -/
abbrev hearHead {k : KLaunch} (t : Thread k) (v g : Nat) : Regs :=
  [(13, (K k)), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, (v % 2)), (1670, (v / 2 % 2)), (1671, (g % 8)), (1672, (g / 8 % 2))]

/-- And before the `j`-th step. -/
abbrev hearStep {k : KLaunch} (t : Thread k) (v g j : Nat) : Regs :=
  [(13, (K k)), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, (v % 2)), (1670, (v / 2 % 2)), (1671, ((g + j) % 8)), (1672, ((g + j) / 8 % 2)), (1674, j)]

theorem hear_in (h : Setup k d) 
    (cont : Go k d t a n 1896 m 2 q [(13, (K k)), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, 0), (1670, 0), (1671, 0), (1672, 0)] F) :
    Go k d t a (n + 29) 363 m 2 q [(13, (K k)), (16, 3), (20, 1), (23, (rk k t.1)), (24, 1), (200, 15), (299, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 716) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 814) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1090) (ns := [3, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1091) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1876) (ns := [3, 3]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1877) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1878) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1879) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1880) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1881) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1882) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1883) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 1884) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1885) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1886) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 1887) (ns := [(rk k t.1), 4294967295]) (w := ((rk k t.1 + 4294967295) % 4294967296)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 1888) (ns := [15]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1889) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 1890) (ns := [15, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1665, 15), (1666, (steps k)), (1667, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1891) (ns := [15, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1892) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1893) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1894) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1895) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, 0), (1670, 0), (1671, 0), (1672, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_out (h : Setup k d) (ho : (rk k t.1) % 2 = 0 ∨ ¬ln t = el t) :
    Go k d t a 17 363 m 2 q [(16, 3), (20, (ind (ln t = el t))), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (299, 1)] [] := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 716) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 814) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1090) (ns := [3, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1091) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1876) (ns := [3, 3]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1877) (ns := [(ind (ln t = el t)), 0]) (w := (ind (¬(ln t = el t)))) h rfl rfl rfl rfl rfl indEq0 ?_
  refine Go.alu (pc := 1878) (ns := [((rk k t.1) % 2), 0]) (w := (ind ((rk k t.1) % 2 = 0))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1879) (ns := [(ind ((rk k t.1) % 2 = 0)), (ind (¬(ln t = el t)))]) (w := (ind ((rk k t.1) % 2 = 0 ∨ ¬ln t = el t))) h rfl rfl rfl rfl rfl ind_or ?_
  refine Go.alu (pc := 1880) (ns := [(ind ((rk k t.1) % 2 = 0 ∨ ¬ln t = el t)), 0]) (w := (ind ((rk k t.1) % 2 = 0 ∨ ¬ln t = el t))) h rfl rfl rfl rfl rfl indOr0 ?_
  refine Go.taken (pc := 1881) h rfl rfl rfl (ind_ne.2 ho) ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)

theorem hear_a (h : Setup k d) {x1664 x1666 x1667 x1668 x1669 x1670 x1671 x1672 : Nat} 
    (cont : Go k d t a n 1899 m 2 q [(13, (K k)), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, x1669), (1670, x1670), (1671, x1671), (1672, x1672), (1674, 0)] F) :
    Go k d t a (n + 3) 1896 m 2 q [(13, (K k)), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, x1669), (1670, x1670), (1671, x1671), (1672, x1672)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1896) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.past (pc := 1897) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1898) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, x1669), (1670, x1670), (1671, x1671), (1672, x1672), (1674, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s0 (h : Setup k d) {x13 x1669 x1670 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 1) (hj : j + 1 < steps k)
    (cont : Go k d t a n 1899 m 2 q [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + (j + 1)) % 8)), (1672, ((g + (j + 1)) / 8 % 2)), (1674, (j + 1))] F) :
    Go k d t a (n + 27) 1899 m 2 q [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + j) % 8)), (1672, ((g + j) / 8 % 2)), (1674, j)] (⟨(v + 1), (j + 1), 1904, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (j + 1), 1905, m, .fence (.restricted (.sharedCta false)), false⟩ :: ⟨(v + 1), (j + 1), 1907, m, .arrive (lead (rk k t.1)) (fullAt ((g + j) % 8)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 1912, m, .arrive 1 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 1917, m, .arrive 3 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1899) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1900) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1901) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1902) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1903) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1904) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1905) h rfl rfl rfl (by omega) nofun ?_
  refine Go.mapa (pc := 1906) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1907) (r := ((rk k t.1 + 4294967295) % 4294967296)) (o := (8 * ((g + j) % 8))) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by unfold lead; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1682 =>  ?_
  refine Go.alu (pc := 1908) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 1909) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1910) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1911) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1912) (r := 1) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1686 =>  ?_
  refine Go.alu (pc := 1913) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1914) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1915) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1916) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1917) (r := 3) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1690 =>  ?_
  refine Go.alu (pc := 1918) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1919) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1920) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1921) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1922) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + (j + 1)) % 8)), (1672, ((g + j) / 8 % 2)), (1674, (j + 1)), (1693, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1923) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1924) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1925) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + (j + 1)) % 8)), (1672, ((g + (j + 1)) / 8 % 2)), (1674, (j + 1))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s1 (h : Setup k d) {x13 x1669 x1670 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 1) (hj : j + 1 = steps k)
    (cont : Go k d t a n 1926 m 2 q [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + steps k) % 8)), (1672, ((g + steps k) / 8 % 2))] F) :
    Go k d t a (n + 27) 1899 m 2 q [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + j) % 8)), (1672, ((g + j) / 8 % 2)), (1674, j)] (⟨(v + 1), (j + 1), 1904, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (j + 1), 1905, m, .fence (.restricted (.sharedCta false)), false⟩ :: ⟨(v + 1), (j + 1), 1907, m, .arrive (lead (rk k t.1)) (fullAt ((g + j) % 8)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 1912, m, .arrive 1 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, false⟩ :: ⟨(v + 1), (j + 1), 1917, m, .arrive 3 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1899) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1900) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1901) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1902) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1903) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1904) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1905) h rfl rfl rfl (by omega) nofun ?_
  refine Go.mapa (pc := 1906) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1907) (r := ((rk k t.1 + 4294967295) % 4294967296)) (o := (8 * ((g + j) % 8))) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by unfold lead; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1682 =>  ?_
  refine Go.alu (pc := 1908) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 1909) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1910) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1911) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1912) (r := 1) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1686 =>  ?_
  refine Go.alu (pc := 1913) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1914) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1915) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1916) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1917) (r := 3) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1690 =>  ?_
  refine Go.alu (pc := 1918) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1919) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1920) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1921) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + steps k) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1922) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + steps k) % 8)), (1672, ((g + j) / 8 % 2)), (1674, (j + 1)), (1693, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1923) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1924) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1925) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (1664, ((rk k t.1 + 4294967295) % 4294967296)), (1666, (steps k)), (1667, 2), (1668, 8), (1669, x1669), (1670, x1670), (1671, ((g + steps k) % 8)), (1672, ((g + steps k) / 8 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_c1 (h : Setup k d) {x13 x1664 x1666 x1667 x1668 x1671 x1672 : Nat} {S v : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 1896 m 2 q [(13, x13), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, ((v + 1) % 2)), (1670, ((v + 1) / 2 % 2)), (1671, x1671), (1672, x1672)] F) :
    Go k d t a (n + 30) 1926 m 2 q [(13, x13), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, (v % 2)), (1670, (v / 2 % 2)), (1671, x1671), (1672, x1672)] (⟨(v + 1), (S + 1), 1931, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 1934, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 1943, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 1945, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 1949, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1926) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1927) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1928) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1929) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1930) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1931) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1932) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1933) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1934) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1935) h rfl rfl rfl ?_
  refine Go.alu (pc := 1936) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.overNot (pc := 1937) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1938) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1939) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1940) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1941) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1942) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1943) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1944) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 1945) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1946) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1947) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1948) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1949) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1713 =>  ?_
  refine Go.sel (b' := [(13, x13), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, (v % 2)), (1670, (v / 2 % 2)), (1671, x1671), (1672, x1672), (1709, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1950) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1951) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1952) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1953) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1954) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 1955) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, ((v + 1) % 2)), (1670, ((v + 1) / 2 % 2)), (1671, x1671), (1672, x1672)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_c0 (h : Setup k d) {x13 x1664 x1666 x1667 x1668 x1671 x1672 : Nat} {S v : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1956 m 2 q [] F) :
    Go k d t a (n + 30) 1926 m 2 q [(13, x13), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, (v % 2)), (1670, (v / 2 % 2)), (1671, x1671), (1672, x1672)] (⟨(v + 1), (S + 1), 1931, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 1934, m, .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 1943, m, .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 1945, m, .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 1949, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1926) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1927) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1928) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1929) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1930) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1931) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1932) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1933) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1934) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1935) h rfl rfl rfl ?_
  refine Go.alu (pc := 1936) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.movNot (pc := 1937) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1938) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1939) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1940) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1941) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1942) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1943) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1944) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 1945) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1946) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1947) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1948) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1949) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1713 =>  ?_
  refine Go.sel (b' := [(13, x13), (1664, x1664), (1666, x1666), (1667, x1667), (1668, x1668), (1669, (v % 2)), (1670, (v / 2 % 2)), (1671, x1671), (1672, x1672), (1709, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1950) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1951) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1952) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1953) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1954) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 1955) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.GemmListener
