import Kernels.GatedDelta.SpellActs

/-! # The script of warps 0 to 3 -/

namespace Lachesis.GatedDelta
open Front Flow

namespace Cue
variable (pos : Nat) (x : Channel) (b : Bool) (j u : Nat) (s : Seat) (z : Zone)

abbrev w : Cue := ⟨pos,.wait x b j u,[]⟩
abbrev g : Cue := ⟨pos,.tell x b j u s none,[]⟩
abbrev f (f : Fence) : Cue := ⟨pos,.fence f,[]⟩
abbrev after : Cue := f pos .tcAfter
abbrev pre : Cue := f pos .tcBefore
abbrev proxy : Cue := f pos (.proxy (.sp .shared))
abbrev join (flag : Bool) : Cue := ⟨pos,.join (.tc flag),[]⟩
abbrev bar (y : Bar) : Cue := ⟨pos,.bar y,[]⟩
abbrev warp : Cue := ⟨pos,.warp pos,[]⟩
/-- A read of a stage's bytes, whichever, and one of the thread's own as its line says. -/
abbrev any : Cue := ⟨pos,.none,[{ zone := z, j := j }]⟩
abbrev rd : Cue := ⟨pos,.none,[{ zone := z, j := j, part := .own pos }]⟩
abbrev wr : Cue := ⟨pos,.none,[{ zone := z, j := j, part := .own pos, write := true }]⟩
abbrev tl (sh : TcShape) (n half row col : Nat) : Cue := ⟨pos,.none,[{ zone := z, j := j, part := .span sh n half row col, how := some .tcLd, operand := some .tmem }]⟩
abbrev ts (sh : TcShape) (n half row col : Nat) : Cue := ⟨pos,.none,[{ zone := z, j := j, part := .span sh n half row col, how := some .tcSt, write := true }]⟩
end Cue

namespace Inverse
open Cue

/-- A pair's gates and weights. The reads of the gates from line 585 on are of either chunk. -/
def blockA : List Cue :=
  [w 562 .gate false 0 0, any 572 0 .gate, w 576 .gate false 1 0, ⟨585,.none,[{ zone := .gate, j := 1 },{ zone := .gate }]⟩,
   g 985 .gate true 0 0 .thread, g 986 .gate true 1 0 .thread, w 990 .beta false 0 0, any 1000 0 .beta, w 1004 .beta false 1 0, any 1014 1 .beta]

/-- The inverses; the lanes of a half `h` of the warps join one of the two. -/
def blockB (h : Nat) : List Cue :=
  [w 1018 .inverse true 0 0, w 1025 .kk false 0 0, after 1026, tl 1027 0 .kk .s16x32bx2 16 16 0 256, tl 1036 0 .kk .s16x32bx2 16 16 0 288, join 1045 false, pre 1046, g 1047 .kk true 0 0 .thread,
   wr 1095 0 .inverse, wr 1100 0 .inverse, wr 1145 0 .inverse, wr 1150 0 .inverse,
   w 1154 .inverse true 1 0, proxy 1160, w 1161 .kk false 1 0, after 1162, tl 1163 1 .kk .s16x32bx2 16 16 0 320, tl 1172 1 .kk .s16x32bx2 16 16 0 352, join 1181 false, pre 1182, g 1183 .kk true 1 0 .thread,
   wr 1231 1 .inverse, wr 1236 1 .inverse, wr 1281 1 .inverse, wr 1286 1 .inverse,
   bar 1288 .inverse, rd 1291 h .inverse, wr 1413 h .inverse,
   bar 1414 .inverse, rd 1423 0 .inverse, rd 1427 0 .inverse, rd 1441 0 .inverse, warp 1445, wr 1446 0 .inverse, rd 1454 1 .inverse, rd 1458 1 .inverse, rd 1470 1 .inverse, warp 1474, wr 1475 1 .inverse,
   bar 1476 .inverse, rd 1485 h .inverse, rd 1489 h .inverse, rd 1493 h .inverse, warp 1514, wr 1517 h .inverse,
   bar 1518 .inverse, rd 1526 h .inverse, rd 1532 h .inverse, rd 1536 h .inverse, rd 1541 h .inverse, rd 1542 h .inverse, rd 1543 h .inverse, rd 1569 h .inverse, rd 1571 h .inverse, rd 1572 h .inverse, rd 1573 h .inverse,
   bar 1598 .inverse, wr 1604 h .inverse, wr 1610 h .inverse]

/-- Their columns times the weights, and the products of queries and keys. -/
def blockC : List Cue :=
  [bar 1611 .inverse, any 1615 0 .beta, any 1616 0 .beta, any 1617 0 .beta, any 1618 0 .beta, any 1619 0 .beta, any 1620 0 .beta, any 1621 0 .beta, any 1622 0 .beta,
   rd 1624 0 .inverse, rd 1626 0 .inverse, rd 1628 0 .inverse, rd 1630 0 .inverse, wr 1744 0 .inverse, wr 1746 0 .inverse, wr 1748 0 .inverse, wr 1750 0 .inverse,
   proxy 1751, g 1752 .inverse false 0 0 .thread, g 1753 .beta true 0 0 .thread,
   any 1757 1 .beta, any 1758 1 .beta, any 1759 1 .beta, any 1760 1 .beta, any 1761 1 .beta, any 1762 1 .beta, any 1763 1 .beta, any 1764 1 .beta,
   rd 1766 1 .inverse, rd 1768 1 .inverse, rd 1770 1 .inverse, rd 1772 1 .inverse, wr 1886 1 .inverse, wr 1888 1 .inverse, wr 1890 1 .inverse, wr 1892 1 .inverse,
   proxy 1893, g 1894 .inverse false 1 0 .thread, g 1895 .beta true 1 0 .thread,
   w 1896 .weights true 0 0, proxy 1897, w 1898 .kk false 0 1, after 1899, tl 1900 0 .kk .s16x32bx2 16 16 0 256, wr 1941 0 .weights, wr 1942 0 .weights, tl 1943 0 .kk .s16x32bx2 16 16 0 288, wr 1984 0 .weights, wr 1985 0 .weights,
   proxy 1986, join 1987 false, pre 1988, g 1989 .kk true 0 1 .thread, g 1990 .weights false 0 0 .thread,
   w 1991 .weights true 1 0, proxy 1993, w 1994 .kk false 1 1, after 1995, tl 1996 1 .kk .s16x32bx2 16 16 0 320, wr 2037 1 .weights, wr 2038 1 .weights, tl 2039 1 .kk .s16x32bx2 16 16 0 352, wr 2080 1 .weights, wr 2081 1 .weights,
   proxy 2082, join 2083 false, pre 2084, g 2085 .kk true 1 1 .thread, g 2086 .weights false 1 0 .thread]

def block (h : Nat) : List Cue := blockA ++ blockB h ++ blockC

def linesB : List Nat := [1018,1025,1026,1027,1036,1045,1046,1047,1095,1100,1145,1150,1154,1160,1161,1162,1163,1172,1181,1182,1183,1231,1236,1281,1286,1288,1291,1314,1320,1324,1330,1334,1338,1344,1348,1352,1356,1362,1366,1370,1374,1378,1384,1388,1392,1396,1400,1404,1413,1414,1423,1427,1429,1441,1443,1445,1446,1454,1458,1459,1470,1472,1474,1475,1476,1485,1489,1490,1491,1493,1506,1507,1514,1517,1518,1526,1532,1536,1541,1542,1543,1544,1545,1546,1547,1548,1549,1550,1551,1569,1571,1572,1573,1578,1579,1580,1581,1586,1587,1588,1589,1598,1604,1610]

set_option maxRecDepth 100000 in
theorem cuesB {h p i n : Nat} : cues (noted (blockB h)) (part2 p i n) = blockB h :=
  cues_eq (P := linesB) (Q := [1018,1025,1026,1027,1036,1045,1046,1047,1095,1100,1145,1150,1154,1160,1161,1162,1163,1172,1181,1182,1183,1231,1236,1281,1286,1288,1291,1413,1414,1423,1427,1441,1445,1446,1454,1458,1470,1474,1475,1476,1485,1489,1493,1514,1517,1518,1526,1532,1536,1541,1542,1543,1569,1571,1572,1573,1598,1604,1610]) rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cuesC {p i n : Nat} : cues (noted blockC) (kept p i n ++ weighed p i n) = blockC :=
  cues_eq (P := blockC.map Cue.pos) (Q := blockC.map Cue.pos) rfl rfl (by decide +kernel)

variable {k : KLaunch} {t : Thread k} {i n pc : Nat}

theorem own_op (hp : t.2.val < 128) : Own.op t.2 n pc = Code.at_ pc (part2 t.2 0 n ++ kept t.2 0 n ++ weighed t.2 0 n) := by rw [Own.op,Own.code,ite_eq_left hp]

theorem row_lt {p : Nat} (hp : p < 128) : row p < 64 := by unfold row; omega
theorem col_le {p : Nat} : col p ≤ 16 := by unfold col; omega

/-- The lines at which the warps' lanes name rows, to load and to store. -/
def rowed : List Nat := [1423,1427,1441,1454,1458,1470,1485,1489,1493,1526,1532,1536,1541,1542,1543,1569,1571,1572,1573]
def rowed' : List Nat := [1446,1475,1517,1604,1610]

macro "fine_line" hp:term : tactic => `(tactic| first
  | exact trivial
  | exact Cued.take rfl
  | exact Cued.give rfl Cued.seat
  | exact Cued.fence rfl
  | exact Cued.warp rfl
  | exact Cued.bar rfl
  | exact Cued.join rfl
  | exact Cued.tcLd rfl
  | exact Cued.tcSt rfl (by decide)
  | exact Cued.ld rfl ((own_op $hp).trans rfl)
  | exact Cued.st rfl ((own_op $hp).trans rfl))

set_option maxRecDepth 100000 in
theorem finesB (hp : t.2.val < 128) (fit : ∀ pc ∈ rowed ++ rowed', Tree.Spells.Fit t n pc) (clear : ∀ pc ∈ rowed', Own.Clear t.2 n pc) : Cueds t i n (noted (blockB (t.2/64))) (part2 t.2 i n) := by
  refine .append (.append ?_ ?_) ?_
  all_goals
    repeat' first
      | exact trivial
      | refine And.intro (by fine_line hp) ?_
      | refine And.intro (Cued.ldm rfl ((own_op hp).trans rfl) (fit _ (by decide))) ?_
      | refine And.intro (Cued.stm rfl ((own_op hp).trans rfl) (fit _ (by decide)) (clear _ (by decide))) ?_

set_option maxRecDepth 100000 in
theorem finesC (hp : t.2.val < 128) : Cueds t i n (noted blockC) (kept t.2 i n ++ weighed t.2 i n) := by
  refine .append ?_ ?_
  all_goals
    repeat' first
      | exact trivial
      | refine And.intro (by fine_line hp) ?_
      | refine And.intro (Cued.any (j := 0) rfl (by simp) (.head _) rfl (by simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place]; omega) (by have := @col_le t.2; simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place,List.length_cons,List.length_nil]; omega)) ?_
      | refine And.intro (Cued.any (j := 1) rfl (by simp) (.head _) rfl (by simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place]; omega) (by have := @col_le t.2; simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place,List.length_cons,List.length_nil]; omega)) ?_

end Inverse
end Lachesis.GatedDelta
