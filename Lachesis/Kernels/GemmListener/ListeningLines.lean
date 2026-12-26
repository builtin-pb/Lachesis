import Kernels.GemmListener.ListeningBase

/-! # The listening warp, line by line

Written by `scripts/listening.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at a square's head, in a block of a rank of parity `p`. -/
abbrev hearHead {k : KLaunch} (t : Thread k) (p v g : Nat) : Regs :=
  [(13, (K k)), (24, p), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, (1 - p)), (1633, (1 - p)), (1634, (v % 2)), (1635, p), (1636, p), (1637, (v / 2 % 2)), (1638, (g % 8)), (1639, (g / 8 % 2))]

/-- And before the `j`-th step. -/
abbrev hearStep {k : KLaunch} (t : Thread k) (p v g j : Nat) : Regs :=
  [(13, (K k)), (24, p), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, (1 - p)), (1633, (1 - p)), (1634, (v % 2)), (1635, p), (1636, p), (1637, (v / 2 % 2)), (1638, (g % 8)), (1639, (g / 8 % 2)), (1648, j), (1649, ((g + j) / 8 % 2)), (1650, ((g + j) % 8))]

theorem hear_in0 (h : Setup k d) 
    (cont : Go k d t a n 1859 m 2 q [(13, (K k)), (24, 0), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, 0), (1635, 0), (1636, 0), (1637, 0), (1638, 0), (1639, 0)] F) :
    Go k d t a (n + 39) 360 m 2 q [(13, (K k)), (16, 3), (23, (rk k t.1)), (24, 0), (197, 15), (296, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 689) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 787) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1045) (ns := [3, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1046) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1829) (ns := [3, 3]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1830) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1831) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1832) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1833) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 1834) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1835) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1836) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 1837) (ns := [(rk k t.1), 4294967295]) (w := ((rk k t.1 + 4294967295) % 4294967296)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 1838) (ns := [15]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1839) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 1840) (ns := [15, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1841) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1842) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1843) (ns := [15, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (1612, 1), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1619, 15), (1620, (steps k)), (1623, 1), (1624, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1844) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1845) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1846) (ns := [15, 2]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1847) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1848) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1849) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1850) (ns := [15, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1851) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1852) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1853) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1854) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1855) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1856) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1857) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1858) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, 0), (1635, 0), (1636, 0), (1637, 0), (1638, 0), (1639, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_in1 (h : Setup k d) 
    (cont : Go k d t a n 1859 m 2 q [(13, (K k)), (24, 1), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, 0), (1635, 1), (1636, 1), (1637, 0), (1638, 0), (1639, 0)] F) :
    Go k d t a (n + 39) 360 m 2 q [(13, (K k)), (16, 3), (23, (rk k t.1)), (24, 1), (197, 15), (296, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 687) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 688) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 689) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 690) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 786) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 787) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1045) (ns := [3, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1046) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1829) (ns := [3, 3]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1830) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1831) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1832) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1833) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 1834) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1835) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1836) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 1837) (ns := [(rk k t.1), 4294967295]) (w := ((rk k t.1 + 4294967295) % 4294967296)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 1838) (ns := [15]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1839) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 1840) (ns := [15, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1841) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1842) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1843) (ns := [15, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (1612, 0), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1619, 15), (1620, (steps k)), (1623, 0), (1624, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1844) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1845) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1846) (ns := [15, 2]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1847) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1848) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1849) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1850) (ns := [15, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1851) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1852) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1853) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1854) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1855) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1856) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1857) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1858) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (1617, (steps k)), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, 0), (1635, 1), (1636, 1), (1637, 0), (1638, 0), (1639, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_a (h : Setup k d) {x24 x1617 x1618 x1620 x1626 x1633 x1634 x1635 x1636 x1637 x1638 x1639 : Nat} {v : Nat}
    (cont : ∀ u1863 z1863 : Nat, Go k d t a n 1864 (m + 1) 2 { q with fl := u1863 != 0 } [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639), (1640, 0), (1643, 0), (1644, z1863), (1645, u1863)] F) :
    Go k d t a (n + 5) 1859 m 2 q [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639)] (⟨(v + 1), 0, 1863, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1859) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 1860) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1861) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1862) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1863) h rfl rfl rfl (by omega) rfl fun u1863 z1863 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639), (1640, 0), (1643, 0), (1644, z1863), (1645, u1863)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u1863 z1863

theorem hear_b1 (h : Setup k d) {x24 x1617 x1618 x1620 x1626 x1633 x1634 x1635 x1636 x1637 x1638 x1639 : Nat} {u z : Nat} (hf : u ≠ 0)
    (cont : Go k d t a n 1872 m 2 q [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639), (1648, 0), (1649, x1639), (1650, x1638)] F) :
    Go k d t a (n + 8) 1864 m 2 q [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639), (1640, 0), (1643, 0), (1644, z), (1645, u)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 1864) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1865) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1866) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1867) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1868) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1869) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1870) (ns := [x1639]) (w := x1639) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1871) (ns := [x1638]) (w := x1638) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639), (1648, 0), (1649, x1639), (1650, x1638)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_b0 (h : Setup k d) {x24 x1617 x1618 x1620 x1626 x1633 x1634 x1635 x1636 x1637 x1638 x1639 : Nat} {u z : Nat} (hf : u = 0)
    (cont : Go k d t a n 1907 m 2 q [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639)] F) :
    Go k d t a (n + 5) 1864 m 2 q [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639), (1640, 0), (1643, 0), (1644, z), (1645, u)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.past (pc := 1864) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1865) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1866) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1867) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1868) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, (K k)), (24, x24), (1617, x1617), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, x1634), (1635, x1635), (1636, x1636), (1637, x1637), (1638, x1638), (1639, x1639)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s00 (h : Setup k d) {x13 x1617 x1634 x1637 x1638 x1639 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 0) (hq : q.fl = true) (hj : j + 1 < steps k)
    (cont : Go k d t a n 1872 m 2 q [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + (j + 1)) / 8 % 2)), (1650, ((g + (j + 1)) % 8))] F) :
    Go k d t a (n + 27) 1872 m 2 q [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639), (1648, j), (1649, ((g + j) / 8 % 2)), (1650, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1877, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1878, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1886, m, .arrive 0 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1894, m, .arrive 2 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1872) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1873) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1874) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1875) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1876) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1877) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1878) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.taken (pc := 1879) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1882) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 1883) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1884) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1885) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1886) (r := 0) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1662 =>  ?_
  refine Go.taken (pc := 1887) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1891) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1892) (ns := [2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1893) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1894) (r := 2) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1668 =>  ?_
  refine Go.taken (pc := 1895) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1899) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1900) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1901) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1902) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1903) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + j) / 8 % 2)), (1650, ((g + (j + 1)) % 8)), (1674, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1904) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1905) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1906) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + (j + 1)) / 8 % 2)), (1650, ((g + (j + 1)) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s01 (h : Setup k d) {x13 x1617 x1634 x1637 x1638 x1639 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 0) (hq : q.fl = true) (hj : j + 1 = steps k)
    (cont : Go k d t a n 1907 m 2 q [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639)] F) :
    Go k d t a (n + 27) 1872 m 2 q [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639), (1648, j), (1649, ((g + j) / 8 % 2)), (1650, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1877, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1878, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1886, m, .arrive 0 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1894, m, .arrive 2 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1872) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1873) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1874) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1875) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1876) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1877) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1878) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.taken (pc := 1879) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1882) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 1883) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1884) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1885) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1886) (r := 0) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1662 =>  ?_
  refine Go.taken (pc := 1887) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1891) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1892) (ns := [2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1893) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1894) (r := 2) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1668 =>  ?_
  refine Go.taken (pc := 1895) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1899) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1900) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1901) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1902) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1903) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + j) / 8 % 2)), (1650, ((g + (j + 1)) % 8)), (1674, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1904) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1905) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1906) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 1), (1633, 1), (1634, x1634), (1635, 0), (1636, 0), (1637, x1637), (1638, x1638), (1639, x1639)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s10 (h : Setup k d) {x13 x1617 x1634 x1637 x1638 x1639 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 1) (hq : q.fl = true) (hj : j + 1 < steps k)
    (cont : Go k d t a n 1872 m 2 q [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + (j + 1)) / 8 % 2)), (1650, ((g + (j + 1)) % 8))] F) :
    Go k d t a (n + 29) 1872 m 2 q [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639), (1648, j), (1649, ((g + j) / 8 % 2)), (1650, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1877, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1878, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1881, m, .arrive (lead (rk k t.1)) (fullAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1890, m, .arrive 1 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1898, m, .arrive 3 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1872) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1873) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1874) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1875) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1876) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1877) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1878) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.past (pc := 1879) h rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1880) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1881) (r := ((rk k t.1 + 4294967295) % 4294967296)) (o := (8 * ((g + j) % 8))) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by unfold lead; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1658 =>  ?_
  refine Go.alu (pc := 1882) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.taken (pc := 1883) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1887) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1888) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1889) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1890) (r := 1) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1665 =>  ?_
  refine Go.taken (pc := 1891) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1895) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1896) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1897) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1898) (r := 3) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1671 =>  ?_
  refine Go.alu (pc := 1899) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1900) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1901) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + j) / 8 % 2)), (1672, (((g + j) % 8) + 1)), (1673, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1902) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1903) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1904) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1905) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1906) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + (j + 1)) / 8 % 2)), (1650, ((g + (j + 1)) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s11 (h : Setup k d) {x13 x1617 x1634 x1637 x1638 x1639 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 1) (hq : q.fl = true) (hj : j + 1 = steps k)
    (cont : Go k d t a n 1907 m 2 q [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639)] F) :
    Go k d t a (n + 29) 1872 m 2 q [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639), (1648, j), (1649, ((g + j) / 8 % 2)), (1650, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1877, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1878, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1881, m, .arrive (lead (rk k t.1)) (fullAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1890, m, .arrive 1 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1898, m, .arrive 3 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1872) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1873) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1874) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1875) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1876) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1877) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1878) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.past (pc := 1879) h rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1880) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1881) (r := ((rk k t.1 + 4294967295) % 4294967296)) (o := (8 * ((g + j) % 8))) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by unfold lead; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1658 =>  ?_
  refine Go.alu (pc := 1882) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.taken (pc := 1883) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1887) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1888) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1889) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1890) (r := 1) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1665 =>  ?_
  refine Go.taken (pc := 1891) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1895) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1896) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1897) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1898) (r := 3) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1671 =>  ?_
  refine Go.alu (pc := 1899) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1900) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1901) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639), (1648, (j + 1)), (1649, ((g + j) / 8 % 2)), (1672, (((g + j) % 8) + 1)), (1673, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1902) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1903) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1904) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1905) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1906) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1617, x1617), (1618, ((rk k t.1 + 4294967295) % 4294967296)), (1620, (steps k)), (1626, 0), (1633, 0), (1634, x1634), (1635, 1), (1636, 1), (1637, x1637), (1638, x1638), (1639, x1639)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_c1 (h : Setup k d) {x13 x24 x1618 x1620 x1626 x1633 x1635 x1636 : Nat} {S v g : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 1859 (m + 1) 2 q [(13, x13), (24, x24), (1617, (steps k)), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, ((v + 1) % 2)), (1635, x1635), (1636, x1636), (1637, ((v + 1) / 2 % 2)), (1638, ((g + steps k) % 8)), (1639, ((g + steps k) / 8 % 2))] F) :
    Go k d t a (n + 43) 1907 m 2 q [(13, x13), (24, x24), (1617, (steps k)), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, (v % 2)), (1635, x1635), (1636, x1636), (1637, (v / 2 % 2)), (1638, (g % 8)), (1639, (g / 8 % 2))] (⟨(v + 1), (S + 1), 1919, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 1925, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 1928, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 1937, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 1939, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 1943, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1907) (ns := [(steps k), 7]) (w := (ind (7 < steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1908) (ns := [(steps k), 8]) (w := (ind (steps k < 8))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 1909) (ns := [(g % 8), (steps k)]) (w := (g % 8 + steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1910) (ns := [(g % 8 + steps k), 7]) (w := (ind (7 < g % 8 + steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1911) (ns := [(ind (steps k < 8)), (ind (7 < g % 8 + steps k))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl ind_and ?_
  refine Go.alu (pc := 1912) (ns := [1, 0, (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1913) (ns := [(g % 8 + steps k), 3]) (w := ((g % 8 + steps k) / 8)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1914) (ns := [((g % 8 + steps k) / 8), 1]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1915) (ns := [((g % 8 + steps k) / 8 % 2), 0, (ind (7 < steps k))]) (w := (if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0)) h rfl rfl rfl rfl rfl (selInd rfl) ?_
  refine Go.alu (pc := 1916) (ns := [(if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0), (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by split <;> omega) (by split <;> split <;> omega)) ?_
  refine Go.alu (pc := 1917) (ns := [((g % 8 + steps k) / 8 % 2), (g / 8 % 2)]) (w := ((g + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((xorBits (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1918) (ns := [(g % 8 + steps k), 7]) (w := ((g + steps k) % 8)) h rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.wbar (pc := 1919) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 1920) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1921) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1922) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1923) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1924) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1925) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1926) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1927) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1928) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1929) h rfl rfl rfl ?_
  refine Go.alu (pc := 1930) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (1617, (steps k)), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, (v % 2)), (1635, x1635), (1636, x1636), (1637, (v / 2 % 2)), (1638, ((g + steps k) % 8)), (1639, ((g + steps k) / 8 % 2)), (1688, (adr (rk k t.1) (8 * (v % 2)))), (1694, (a v)), (1695, (ind (more (a v) = true))), (1696, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.overNot (pc := 1931) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1932) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1933) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1934) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1935) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1936) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1937) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1938) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 1939) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1940) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1941) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1942) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1943) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1704 =>  ?_
  refine Go.alu (pc := 1944) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1945) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1946) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1947) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1948) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 1949) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (1617, (steps k)), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, ((v + 1) % 2)), (1635, x1635), (1636, x1636), (1637, ((v + 1) / 2 % 2)), (1638, ((g + steps k) % 8)), (1639, ((g + steps k) / 8 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_c0 (h : Setup k d) {x13 x24 x1618 x1620 x1626 x1633 x1635 x1636 : Nat} {S v g : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1950 (m + 1) 2 q [] F) :
    Go k d t a (n + 43) 1907 m 2 q [(13, x13), (24, x24), (1617, (steps k)), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, (v % 2)), (1635, x1635), (1636, x1636), (1637, (v / 2 % 2)), (1638, (g % 8)), (1639, (g / 8 % 2))] (⟨(v + 1), (S + 1), 1919, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 1925, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 1928, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 1937, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 1939, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 1943, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1907) (ns := [(steps k), 7]) (w := (ind (7 < steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1908) (ns := [(steps k), 8]) (w := (ind (steps k < 8))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 1909) (ns := [(g % 8), (steps k)]) (w := (g % 8 + steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1910) (ns := [(g % 8 + steps k), 7]) (w := (ind (7 < g % 8 + steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1911) (ns := [(ind (steps k < 8)), (ind (7 < g % 8 + steps k))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl ind_and ?_
  refine Go.alu (pc := 1912) (ns := [1, 0, (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1913) (ns := [(g % 8 + steps k), 3]) (w := ((g % 8 + steps k) / 8)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1914) (ns := [((g % 8 + steps k) / 8), 1]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1915) (ns := [((g % 8 + steps k) / 8 % 2), 0, (ind (7 < steps k))]) (w := (if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0)) h rfl rfl rfl rfl rfl (selInd rfl) ?_
  refine Go.alu (pc := 1916) (ns := [(if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0), (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by split <;> omega) (by split <;> split <;> omega)) ?_
  refine Go.alu (pc := 1917) (ns := [((g % 8 + steps k) / 8 % 2), (g / 8 % 2)]) (w := ((g + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((xorBits (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1918) (ns := [(g % 8 + steps k), 7]) (w := ((g + steps k) % 8)) h rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.wbar (pc := 1919) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 1920) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1921) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1922) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1923) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1924) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1925) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1926) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1927) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1928) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1929) h rfl rfl rfl ?_
  refine Go.alu (pc := 1930) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (1617, (steps k)), (1618, x1618), (1620, x1620), (1626, x1626), (1633, x1633), (1634, (v % 2)), (1635, x1635), (1636, x1636), (1637, (v / 2 % 2)), (1638, ((g + steps k) % 8)), (1639, ((g + steps k) / 8 % 2)), (1688, (adr (rk k t.1) (8 * (v % 2)))), (1694, (a v)), (1695, (ind (more (a v) = true))), (1696, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.movNot (pc := 1931) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1932) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1933) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1934) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1935) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1936) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1937) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1938) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 1939) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1940) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1941) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1942) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1943) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1704 =>  ?_
  refine Go.alu (pc := 1944) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1945) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1946) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1947) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1948) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 1949) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.GemmListener
