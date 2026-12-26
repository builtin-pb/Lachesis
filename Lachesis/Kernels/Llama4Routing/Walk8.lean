import Kernels.Llama4Routing.Walk7

/-! # The places of the tokens of a block that need not be full -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

set_option maxHeartbeats 4000000 in
theorem lookG0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 0 < n) (hj : tok t.2.val b 0 < tokens k) (hxe : (x 0).1 < 2 ^ 32)
    (cont : Go k d t N 1595 m ([(1125, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1128, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1558 m ([(1111, 1024 * b + t.2.val)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 0 (x 0) K) := by
  route_token 0

set_option maxHeartbeats 4000000 in
theorem lookG1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 1 < n) (hj : tok t.2.val b 1 < tokens k) (hxe : (x 1).1 < 2 ^ 32)
    (cont : Go k d t N 1631 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1159, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1598 m ([(1125, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1128, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1140, 1024 * b + t.2.val + 128)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 1 (x 1) K) := by
  route_token 1

set_option maxHeartbeats 4000000 in
theorem lookG2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 2 < n) (hj : tok t.2.val b 2 < tokens k) (hxe : (x 2).1 < 2 ^ 32)
    (cont : Go k d t N 1668 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1179, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1634 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1159, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1165, 1024 * b + t.2.val + 256)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 2 (x 2) K) := by
  route_token 2

set_option maxHeartbeats 4000000 in
theorem lookG3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 3 < n) (hj : tok t.2.val b 3 < tokens k) (hxe : (x 3).1 < 2 ^ 32)
    (cont : Go k d t N 1705 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1205, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1671 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1179, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1191, 1024 * b + t.2.val + 384)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 3 (x 3) K) := by
  route_token 3

set_option maxHeartbeats 4000000 in
theorem lookG4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 4 < n) (hj : tok t.2.val b 4 < tokens k) (hxe : (x 4).1 < 2 ^ 32)
    (cont : Go k d t N 1742 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1231, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1237, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1708 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1205, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1217, 1024 * b + t.2.val + 512)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 4 (x 4) K) := by
  route_token 4

set_option maxHeartbeats 4000000 in
theorem lookG5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 5 < n) (hj : tok t.2.val b 5 < tokens k) (hxe : (x 5).1 < 2 ^ 32)
    (cont : Go k d t N 1778 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1257, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1745 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1231, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1237, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1243, 1024 * b + t.2.val + 640)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 5 (x 5) K) := by
  route_token 5

set_option maxHeartbeats 4000000 in
theorem lookG6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 6 < n) (hj : tok t.2.val b 6 < tokens k) (hxe : (x 6).1 < 2 ^ 32)
    (cont : Go k d t N 1815 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1282, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1288, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1781 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1257, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1268, 1024 * b + t.2.val + 768)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 6 (x 6) K) := by
  route_token 6

set_option maxHeartbeats 4000000 in
theorem lookG7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 7 < n) (hj : tok t.2.val b 7 < tokens k) (hxe : (x 7).1 < 2 ^ 32)
    (cont : Go k d t N 1850 m ([] ++ keepX k t b n x) K) :
    Go k d t (N + 60) 1817 m ([(1127, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1282, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1288, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k t b n x) (look k t.1.val t.2.val it b 7 (x 7) K) := by
  route_token 7

end Lachesis.Llama4Routing
