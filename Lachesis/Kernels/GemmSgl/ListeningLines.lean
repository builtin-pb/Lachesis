import Kernels.GemmSgl.ListeningBase

/-! # The listening warp, line by line

Written by `scripts/listening.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

/-- The registers at a square's head, in a block of a rank of parity `p`. -/
abbrev hearHead {k : KLaunch} (t : Thread k) (p v g : Nat) : Regs :=
  [(13, (K k)), (24, p), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, (1 - p)), (1656, (1 - p)), (1657, (g % 8)), (1658, p), (1659, p), (1660, (v % 2)), (1661, (v / 2 % 2)), (1662, (g / 8 % 2))]

/-- And before the `j`-th step. -/
abbrev hearStep {k : KLaunch} (t : Thread k) (p v g j : Nat) : Regs :=
  [(13, (K k)), (24, p), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, (1 - p)), (1656, (1 - p)), (1657, (g % 8)), (1658, p), (1659, p), (1660, (v % 2)), (1661, (v / 2 % 2)), (1662, (g / 8 % 2)), (1671, j), (1672, ((g + j) / 8 % 2)), (1673, ((g + j) % 8))]

theorem hear_in0 (h : Setup k d) 
    (cont : Go k d t a n 1690 m 2 q [(13, (K k)), (24, 0), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, 0), (1658, 0), (1659, 0), (1660, 0), (1661, 0), (1662, 0)] F) :
    Go k d t a (n + 39) 346 m 2 q [(13, (K k)), (16, 3), (23, (rk k t.1)), (24, 0), (195, 15), (283, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 668) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 766) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1030) (ns := [3, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1031) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1660) (ns := [3, 3]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1661) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1662) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1663) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1664) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 1665) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1666) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1667) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 1668) (ns := [(rk k t.1), 4294967295]) (w := ((rk k t.1 + 4294967295) % 4294967296)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 1669) (ns := [15]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1670) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 1671) (ns := [15, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1672) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1673) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1674) (ns := [15, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (1635, 1), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1642, 15), (1643, (steps k)), (1646, 1), (1647, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1675) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1676) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1677) (ns := [15, 2]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1678) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1679) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1680) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1681) (ns := [15, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1682) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1683) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1684) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1685) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1686) (ns := [1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1687) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1688) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1689) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 0), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, 0), (1658, 0), (1659, 0), (1660, 0), (1661, 0), (1662, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_in1 (h : Setup k d) 
    (cont : Go k d t a n 1690 m 2 q [(13, (K k)), (24, 1), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, 0), (1658, 1), (1659, 1), (1660, 0), (1661, 0), (1662, 0)] F) :
    Go k d t a (n + 39) 346 m 2 q [(13, (K k)), (16, 3), (23, (rk k t.1)), (24, 1), (195, 15), (283, 1)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [(rk k t.1), 0]) (w := (ind (¬rk k t.1 = 0))) h rfl rfl rfl rfl rfl (neInd (by omega)) ?_
  refine Go.alu (pc := 668) (ns := [1, (ind (¬rk k t.1 = 0))]) (w := 1) h rfl rfl rfl rfl rfl ind1Or ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [3, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 766) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1030) (ns := [3, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1031) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1660) (ns := [3, 3]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1661) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1662) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1663) (ns := [(K k), 127]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1664) (ns := [((K k) + 127), 31]) (w := 0) h rfl rfl rfl rfl rfl (a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega)) ?_
  refine Go.alu (pc := 1665) (ns := [0, 25]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1666) (ns := [((K k) + 127), 0]) (w := ((K k) + 127)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1667) (ns := [((K k) + 127), 7]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega)) ?_
  refine Go.alu (pc := 1668) (ns := [(rk k t.1), 4294967295]) (w := ((rk k t.1 + 4294967295) % 4294967296)) h rfl rfl rfl rfl rfl (a_add ..) ?_
  refine Go.alu (pc := 1669) (ns := [15]) (w := 15) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1670) (ns := [(steps k), 1]) (w := (steps k)) h rfl rfl rfl rfl rfl (a_maxs (by omega) (by omega)) ?_
  refine Go.alu (pc := 1671) (ns := [15, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1672) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1673) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1674) (ns := [15, 2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (1635, 0), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1642, 15), (1643, (steps k)), (1646, 0), (1647, 2)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1675) (ns := [2, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1676) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1677) (ns := [15, 2]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1678) (ns := [3, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1679) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1680) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1681) (ns := [15, 8]) (w := 8) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1682) (ns := [8, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1683) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1684) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1685) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1686) (ns := [0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1687) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1688) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1689) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, 1), (1640, (steps k)), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, 0), (1658, 1), (1659, 1), (1660, 0), (1661, 0), (1662, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_a (h : Setup k d) {x24 x1640 x1641 x1643 x1649 x1656 x1657 x1658 x1659 x1660 x1661 x1662 : Nat} {v : Nat}
    (cont : ∀ u1694 z1694 : Nat, Go k d t a n 1695 (m + 1) 2 { q with fl := u1694 != 0 } [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662), (1663, 0), (1665, 0), (1667, z1694), (1668, u1694)] F) :
    Go k d t a (n + 5) 1690 m 2 q [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662)] (⟨(v + 1), 0, 1694, m, .elect, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1690) (ns := [(K k), 1]) (w := 0) h rfl rfl rfl rfl rfl ((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega))) ?_
  refine Go.alu (pc := 1691) (ns := [4294967295]) (w := 4294967295) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1692) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1693) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.elect (pc := 1694) h rfl rfl rfl (by omega) rfl fun u1694 z1694 =>  ?_
  refine Go.sel (b' := [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662), (1663, 0), (1665, 0), (1667, z1694), (1668, u1694)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont u1694 z1694

theorem hear_b1 (h : Setup k d) {x24 x1640 x1641 x1643 x1649 x1656 x1657 x1658 x1659 x1660 x1661 x1662 : Nat} {u z : Nat} (hf : u ≠ 0)
    (cont : Go k d t a n 1703 m 2 q [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662), (1671, 0), (1672, x1662), (1673, x1657)] F) :
    Go k d t a (n + 8) 1695 m 2 q [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662), (1663, 0), (1665, 0), (1667, z), (1668, u)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.aluYes (pc := 1695) (ns := [1]) (v := 1) h rfl rfl rfl rfl rfl rfl rfl hf ?_
  refine Go.alu (pc := 1696) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1697) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1698) (ns := [0, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 1699) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1700) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1701) (ns := [x1662]) (w := x1662) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1702) (ns := [x1657]) (w := x1657) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662), (1671, 0), (1672, x1662), (1673, x1657)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_b0 (h : Setup k d) {x24 x1640 x1641 x1643 x1649 x1656 x1657 x1658 x1659 x1660 x1661 x1662 : Nat} {u z : Nat} (hf : u = 0)
    (cont : Go k d t a n 1738 m 2 q [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662)] F) :
    Go k d t a (n + 5) 1695 m 2 q [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662), (1663, 0), (1665, 0), (1667, z), (1668, u)] F := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.past (pc := 1695) h rfl rfl rfl hf ?_
  refine Go.alu (pc := 1696) (ns := [z]) (w := z) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1697) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1698) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1699) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, (K k)), (24, x24), (1640, x1640), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, x1657), (1658, x1658), (1659, x1659), (1660, x1660), (1661, x1661), (1662, x1662)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s00 (h : Setup k d) {x13 x1640 x1657 x1660 x1661 x1662 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 0) (hq : q.fl = true) (hj : j + 1 < steps k)
    (cont : Go k d t a n 1703 m 2 q [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + (j + 1)) / 8 % 2)), (1673, ((g + (j + 1)) % 8))] F) :
    Go k d t a (n + 27) 1703 m 2 q [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662), (1671, j), (1672, ((g + j) / 8 % 2)), (1673, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1708, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1709, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1717, m, .arrive 0 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1725, m, .arrive 2 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1703) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1704) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1705) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1706) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1707) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1708) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1709) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.taken (pc := 1710) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1713) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 1714) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1715) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1716) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1717) (r := 0) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1685 =>  ?_
  refine Go.taken (pc := 1718) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1722) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1723) (ns := [2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1724) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1725) (r := 2) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1691 =>  ?_
  refine Go.taken (pc := 1726) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1730) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1731) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1732) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1733) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1734) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + j) / 8 % 2)), (1673, ((g + (j + 1)) % 8)), (1697, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1735) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1736) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1737) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + (j + 1)) / 8 % 2)), (1673, ((g + (j + 1)) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s01 (h : Setup k d) {x13 x1640 x1657 x1660 x1661 x1662 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 0) (hq : q.fl = true) (hj : j + 1 = steps k)
    (cont : Go k d t a n 1738 m 2 q [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662)] F) :
    Go k d t a (n + 27) 1703 m 2 q [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662), (1671, j), (1672, ((g + j) / 8 % 2)), (1673, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1708, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1709, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1717, m, .arrive 0 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1725, m, .arrive 2 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1703) (ns := [0, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1704) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1705) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1706) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1707) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1708) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1709) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.taken (pc := 1710) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1713) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.past (pc := 1714) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1715) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1716) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1717) (r := 0) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1685 =>  ?_
  refine Go.taken (pc := 1718) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1722) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1723) (ns := [2]) (w := 2) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1724) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1725) (r := 2) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1691 =>  ?_
  refine Go.taken (pc := 1726) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1730) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1731) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1732) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1733) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1734) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + j) / 8 % 2)), (1673, ((g + (j + 1)) % 8)), (1697, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1735) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1736) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1737) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, 0), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 1), (1656, 1), (1657, x1657), (1658, 0), (1659, 0), (1660, x1660), (1661, x1661), (1662, x1662)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s10 (h : Setup k d) {x13 x1640 x1657 x1660 x1661 x1662 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 1) (hq : q.fl = true) (hj : j + 1 < steps k)
    (cont : Go k d t a n 1703 m 2 q [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + (j + 1)) / 8 % 2)), (1673, ((g + (j + 1)) % 8))] F) :
    Go k d t a (n + 29) 1703 m 2 q [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662), (1671, j), (1672, ((g + j) / 8 % 2)), (1673, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1708, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1709, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1712, m, .arrive (lead (rk k t.1)) (fullAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1721, m, .arrive 1 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1729, m, .arrive 3 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1703) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1704) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1705) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1706) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1707) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1708) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1709) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.past (pc := 1710) h rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1711) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1712) (r := ((rk k t.1 + 4294967295) % 4294967296)) (o := (8 * ((g + j) % 8))) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by unfold lead; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1681 =>  ?_
  refine Go.alu (pc := 1713) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.taken (pc := 1714) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1718) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1719) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1720) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1721) (r := 1) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1688 =>  ?_
  refine Go.taken (pc := 1722) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1726) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1727) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1728) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1729) (r := 3) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1694 =>  ?_
  refine Go.alu (pc := 1730) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1731) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1732) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + j) / 8 % 2)), (1695, (((g + j) % 8) + 1)), (1696, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1733) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1734) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1735) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1736) (ns := [(j + 1), (steps k)]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.taken (pc := 1737) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + (j + 1)) / 8 % 2)), (1673, ((g + (j + 1)) % 8))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_s11 (h : Setup k d) {x13 x1640 x1657 x1660 x1661 x1662 : Nat} {v g j : Nat} (hr : rk k t.1 % 2 = 1) (hq : q.fl = true) (hj : j + 1 = steps k)
    (cont : Go k d t a n 1738 m 2 q [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662)] F) :
    Go k d t a (n + 29) 1703 m 2 q [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662), (1671, j), (1672, ((g + j) / 8 % 2)), (1673, ((g + j) % 8))] (⟨(v + 1), (j + 1), 1708, m, .wait (fullAt ((g + j) % 8)) (odd ((g + j) / 8 + 1)) .acquire .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1709, m, .fence (.restricted (.sharedCta false)), true⟩ :: ⟨(v + 1), (j + 1), 1712, m, .arrive (lead (rk k t.1)) (fullAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1721, m, .arrive 1 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: ⟨(v + 1), (j + 1), 1729, m, .arrive 3 (emptyAt ((g + j) % 8)) 0 .relaxed .cluster, true⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1703) (ns := [1, 0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1704) (ns := [((g + j) % 8), 3]) (w := (8 * ((g + j) % 8))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1705) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1706) (ns := [(adr (rk k t.1) 0), (8 * ((g + j) % 8))]) (w := (adr (rk k t.1) (8 * ((g + j) % 8)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1707) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1708) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) (u := ((g + j) / 8 % 2)) (hl := fun _ => hq) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.fence (pc := 1709) h rfl rfl rfl (by omega) (fun _ => hq) ?_
  refine Go.past (pc := 1710) h rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1711) (r := (rk k t.1)) (o := (8 * ((g + j) % 8))) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1712) (r := ((rk k t.1 + 4294967295) % 4294967296)) (o := (8 * ((g + j) % 8))) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (by unfold lead; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1681 =>  ?_
  refine Go.alu (pc := 1713) (ns := [(adr (rk k t.1) (8 * ((g + j) % 8))), 64]) (w := (adr (rk k t.1) (8 * ((g + j) % 8) + 64))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.taken (pc := 1714) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1718) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1719) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1720) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1721) (r := 1) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1688 =>  ?_
  refine Go.taken (pc := 1722) h rfl rfl rfl (by decide) ?_
  refine Go.past (pc := 1726) h rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1727) (ns := [3]) (w := 3) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1728) (r := (rk k t.1)) (o := (8 * ((g + j) % 8) + 64)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1729) (r := 3) (o := (8 * ((g + j) % 8) + 64)) (tx := 0) (hl := fun _ => hq) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1694 =>  ?_
  refine Go.alu (pc := 1730) (ns := [j, 1]) (w := (j + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1731) (ns := [((g + j) % 8), 1]) (w := (((g + j) % 8) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1732) (ns := [(((g + j) % 8) + 1), 8]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662), (1671, (j + 1)), (1672, ((g + j) / 8 % 2)), (1695, (((g + j) % 8) + 1)), (1696, (ind ((g + j) % 8 = 7)))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 1733) (ns := [0, (((g + j) % 8) + 1), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) % 8)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1734) (ns := [1, 0, (ind ((g + j) % 8 = 7))]) (w := (ind ((g + j) % 8 = 7))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1735) (ns := [((g + j) / 8 % 2), (ind ((g + j) % 8 = 7))]) (w := ((g + (j + 1)) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.alu (pc := 1736) (ns := [(j + 1), (steps k)]) (w := 0) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_zero (by omega))) ?_
  refine Go.past (pc := 1737) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(13, x13), (24, 1), (1640, x1640), (1641, ((rk k t.1 + 4294967295) % 4294967296)), (1643, (steps k)), (1649, 0), (1656, 0), (1657, x1657), (1658, 1), (1659, 1), (1660, x1660), (1661, x1661), (1662, x1662)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_c1 (h : Setup k d) {x13 x24 x1641 x1643 x1649 x1656 x1658 x1659 : Nat} {S v g : Nat} (hy : more (a v) = true)
    (cont : Go k d t a n 1690 (m + 1) 2 q [(13, x13), (24, x24), (1640, (steps k)), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, ((g + steps k) % 8)), (1658, x1658), (1659, x1659), (1660, ((v + 1) % 2)), (1661, ((v + 1) / 2 % 2)), (1662, ((g + steps k) / 8 % 2))] F) :
    Go k d t a (n + 43) 1738 m 2 q [(13, x13), (24, x24), (1640, (steps k)), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, (g % 8)), (1658, x1658), (1659, x1659), (1660, (v % 2)), (1661, (v / 2 % 2)), (1662, (g / 8 % 2))] (⟨(v + 1), (S + 1), 1750, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 1756, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 1759, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 1768, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 1770, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 1774, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1738) (ns := [(steps k), 7]) (w := (ind (7 < steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1739) (ns := [(steps k), 8]) (w := (ind (steps k < 8))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 1740) (ns := [(g % 8), (steps k)]) (w := (g % 8 + steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1741) (ns := [(g % 8 + steps k), 7]) (w := (ind (7 < g % 8 + steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1742) (ns := [(ind (steps k < 8)), (ind (7 < g % 8 + steps k))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl ind_and ?_
  refine Go.alu (pc := 1743) (ns := [1, 0, (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1744) (ns := [(g % 8 + steps k), 3]) (w := ((g % 8 + steps k) / 8)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1745) (ns := [((g % 8 + steps k) / 8), 1]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1746) (ns := [((g % 8 + steps k) / 8 % 2), 0, (ind (7 < steps k))]) (w := (if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0)) h rfl rfl rfl rfl rfl (selInd rfl) ?_
  refine Go.alu (pc := 1747) (ns := [(if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0), (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by split <;> omega) (by split <;> split <;> omega)) ?_
  refine Go.alu (pc := 1748) (ns := [((g % 8 + steps k) / 8 % 2), (g / 8 % 2)]) (w := ((g + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((xorBits (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1749) (ns := [(g % 8 + steps k), 7]) (w := ((g + steps k) % 8)) h rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.wbar (pc := 1750) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 1751) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1752) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1753) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1754) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1755) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1756) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1757) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1758) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1759) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1760) h rfl rfl rfl ?_
  refine Go.alu (pc := 1761) (ns := [1, 0, (ind (more (a v) = true))]) (w := 1) h rfl rfl rfl rfl rfl (selInd (ite_eq_left hy).symm) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (1640, (steps k)), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, ((g + steps k) % 8)), (1658, x1658), (1659, x1659), (1660, (v % 2)), (1661, (v / 2 % 2)), (1662, ((g + steps k) / 8 % 2)), (1711, (adr (rk k t.1) (8 * (v % 2)))), (1717, (a v)), (1718, (ind (more (a v) = true))), (1719, 1)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.overNot (pc := 1762) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1763) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.overNot (pc := 1764) h rfl rfl rfl (ind_ne.2 hy) ?_
  refine Go.field (pc := 1765) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1766) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.field (pc := 1767) h rfl rfl rfl (ind_ne.2 hy) rfl hy ?_
  refine Go.fence (pc := 1768) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1769) (ns := [1, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 1770) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1771) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1772) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1773) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1774) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1727 =>  ?_
  refine Go.alu (pc := 1775) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1776) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1777) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1778) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1779) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.taken (pc := 1780) h rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (1640, (steps k)), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, ((g + steps k) % 8)), (1658, x1658), (1659, x1659), (1660, ((v + 1) % 2)), (1661, ((v + 1) / 2 % 2)), (1662, ((g + steps k) / 8 % 2))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

theorem hear_c0 (h : Setup k d) {x13 x24 x1641 x1643 x1649 x1656 x1658 x1659 : Nat} {S v g : Nat} (hy : ¬more (a v) = true)
    (cont : Go k d t a n 1781 (m + 1) 2 q [] F) :
    Go k d t a (n + 43) 1738 m 2 q [(13, x13), (24, x24), (1640, (steps k)), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, (g % 8)), (1658, x1658), (1659, x1659), (1660, (v % 2)), (1661, (v / 2 % 2)), (1662, (g / 8 % 2))] (⟨(v + 1), (S + 1), 1750, m, .wbar, false⟩ :: ⟨(v + 1), (S + 1), 1756, (m + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ :: ⟨(v + 1), (S + 1), 1759, (m + 1), .answer (v % 2) v, false⟩ :: ⟨(v + 1), (S + 1), 1768, (m + 1), .fence (.proxy (.sp .shared)), false⟩ :: ⟨(v + 1), (S + 1), 1770, (m + 1), .fence (.restricted (.sharedCta true)), false⟩ :: ⟨(v + 1), (S + 1), 1774, (m + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩ :: F) := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  have hz := h.sizes
  refine Go.alu (pc := 1738) (ns := [(steps k), 7]) (w := (ind (7 < steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1739) (ns := [(steps k), 8]) (w := (ind (steps k < 8))) h rfl rfl rfl rfl rfl (ltInd (by omega)) ?_
  refine Go.alu (pc := 1740) (ns := [(g % 8), (steps k)]) (w := (g % 8 + steps k)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1741) (ns := [(g % 8 + steps k), 7]) (w := (ind (7 < g % 8 + steps k))) h rfl rfl rfl rfl rfl ((a_gtu ..).trans (ind_congr (by omega))) ?_
  refine Go.alu (pc := 1742) (ns := [(ind (steps k < 8)), (ind (7 < g % 8 + steps k))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl ind_and ?_
  refine Go.alu (pc := 1743) (ns := [1, 0, (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1744) (ns := [(g % 8 + steps k), 3]) (w := ((g % 8 + steps k) / 8)) h rfl rfl rfl rfl rfl ((a_shr_div (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1745) (ns := [((g % 8 + steps k) / 8), 1]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((a_low (k := 1) rfl (by decide)).trans rfl) ?_
  refine Go.alu (pc := 1746) (ns := [((g % 8 + steps k) / 8 % 2), 0, (ind (7 < steps k))]) (w := (if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0)) h rfl rfl rfl rfl rfl (selInd rfl) ?_
  refine Go.alu (pc := 1747) (ns := [(if 7 < steps k then ((g % 8 + steps k) / 8 % 2) else 0), (ind ((steps k < 8) ∧ (7 < g % 8 + steps k)))]) (w := ((g % 8 + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by split <;> omega) (by split <;> split <;> omega)) ?_
  refine Go.alu (pc := 1748) (ns := [((g % 8 + steps k) / 8 % 2), (g / 8 % 2)]) (w := ((g + steps k) / 8 % 2)) h rfl rfl rfl rfl rfl ((xorBits (by omega) (by omega)).trans (by omega)) ?_
  refine Go.alu (pc := 1749) (ns := [(g % 8 + steps k), 7]) (w := ((g + steps k) % 8)) h rfl rfl rfl rfl rfl ((a_low (k := 3) rfl (by decide)).trans (by omega)) ?_
  refine Go.wbar (pc := 1750) h rfl rfl rfl (by omega) rfl ?_
  refine Go.alu (pc := 1751) (ns := [(v % 2), 3]) (w := (8 * (v % 2))) h rfl rfl rfl rfl rfl ((a_shl (P := 8) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 1752) (ns := [(rk k t.1) * 2 ^ 24 + 1024]) (w := (adr (rk k t.1) 0)) h rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 1753) (ns := [(adr (rk k t.1) 0), (8 * (v % 2))]) (w := (adr (rk k t.1) (8 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1754) (ns := [(adr (rk k t.1) (8 * (v % 2))), 208]) (w := (adr (rk k t.1) (8 * (v % 2) + 208))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1755) (ns := [10000000]) (w := 10000000) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 1756) (r := (rk k t.1)) (o := (8 * (v % 2) + 208)) (u := (v / 2 % 2)) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) (by rw [parity_odd] <;> omega) ?_
  refine Go.alu (pc := 1757) (ns := [(adr (rk k t.1) (8 * (v % 2))), (8 * (v % 2))]) (w := (adr (rk k t.1) (16 * (v % 2)))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1758) (ns := [(adr (rk k t.1) (16 * (v % 2))), 352]) (w := (adr (rk k t.1) (16 * (v % 2) + 352))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.answer (pc := 1759) (s := (v % 2)) (c := v) h rfl rfl rfl (by omega) (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega) ?_
  refine Go.yes (pc := 1760) h rfl rfl rfl ?_
  refine Go.alu (pc := 1761) (ns := [1, 0, (ind (more (a v) = true))]) (w := 0) h rfl rfl rfl rfl rfl (selInd (ite_eq_right hy).symm) ?_
  refine Go.sel (b' := [(13, x13), (24, x24), (1640, (steps k)), (1641, x1641), (1643, x1643), (1649, x1649), (1656, x1656), (1657, ((g + steps k) % 8)), (1658, x1658), (1659, x1659), (1660, (v % 2)), (1661, (v / 2 % 2)), (1662, ((g + steps k) / 8 % 2)), (1711, (adr (rk k t.1) (8 * (v % 2)))), (1717, (a v)), (1718, (ind (more (a v) = true))), (1719, 0)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.movNot (pc := 1762) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1763) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.movNot (pc := 1764) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1765) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1766) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.past (pc := 1767) h rfl rfl rfl (ind_zero hy) ?_
  refine Go.fence (pc := 1768) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1769) (ns := [0, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.fence (pc := 1770) h rfl rfl rfl (by omega) nofun ?_
  refine Go.alu (pc := 1771) (ns := [(adr (rk k t.1) (8 * (v % 2))), 224]) (w := (adr (rk k t.1) (8 * (v % 2) + 224))) h rfl rfl rfl rfl rfl (sAdd (by omega) (by omega) (by omega)) ?_
  refine Go.alu (pc := 1772) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 1773) (r := (rk k t.1)) (o := (8 * (v % 2) + 224)) h rfl rfl rfl rfl (by omega) (by unfold smBytes; omega) (by omega) ?_
  refine Go.arrive (pc := 1774) (r := 0) (o := (8 * (v % 2) + 224)) (tx := 0) h rfl rfl rfl (by omega) (.inr ⟨rfl, by omega⟩) (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl (by decide) fun v1727 =>  ?_
  refine Go.alu (pc := 1775) (ns := [(v % 2), 1]) (w := ((v % 2) + 1)) h rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 1776) (ns := [((v % 2) + 1), 2]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1777) (ns := [0, ((v % 2) + 1), (ind (v % 2 = 1))]) (w := ((v + 1) % 2)) h rfl rfl rfl rfl rfl (selInd (by split <;> omega)) ?_
  refine Go.alu (pc := 1778) (ns := [1, 0, (ind (v % 2 = 1))]) (w := (ind (v % 2 = 1))) h rfl rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine Go.alu (pc := 1779) (ns := [(v / 2 % 2), (ind (v % 2 = 1))]) (w := ((v + 1) / 2 % 2)) h rfl rfl rfl rfl rfl (xorInd (by decide) (by omega) (by split <;> omega)) ?_
  refine Go.past (pc := 1780) h rfl rfl rfl rfl ?_
  refine Go.sel (b' := []) trivial ?_
  exact cont

end
end Lachesis.GemmSgl
