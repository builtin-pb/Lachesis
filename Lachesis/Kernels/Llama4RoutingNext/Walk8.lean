import Kernels.Llama4RoutingNext.Walk7

/-! # The places of the tokens of a block that need not be full

The kernel tells two ways apart, whether the tokens' places are asked for or not. -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

local notation "null " x:max => ind (Arr.addr k x % 2 ^ 64 = 0 % 2 ^ 64)

set_option hygiene false in
/-- The thread is done with a block at its first token past the last. -/
macro "token_there" j:num : tactic => `(tactic| (
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  go
  refine Go.bra h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    rw [look_skip (by unfold tok; omega)]
    exact Go.over (C := []) (tl := keepX k ac t b n x) (exit (by unfold tok; omega)) (by omega) (by over) lookX trivial
  rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
  have hk : 1024 * b + t.2.val + 128 * $j < ac := by omega
  have hj : tok t.2.val b $j < ac := by unfold tok; omega
  have hjn := (hn $j (by decide)).2 hj))

set_option hygiene false in
/-- The token's place, or -1, which is asked for. -/
macro "place_there" j:num : tactic => `(tactic| (
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := h.addr_le hn0
  have hn := hn0
  place_at
  place_store $j))

set_option maxHeartbeats 4000000 in
theorem lookG0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 0).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2433 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 0 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2401 m ([(1496, 1024 * b + t.2.val)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 0 (x 0) K) := by
  token_there 0
  route_token 0 skip

set_option maxHeartbeats 4000000 in
theorem lookG1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 1).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2464 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 1 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2433 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 1 (x 1) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 1 by
    rw [a_add]; omega
  token_there 1
  route_token 1 skip

set_option maxHeartbeats 4000000 in
theorem lookG2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 2).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2495 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 2 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2464 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 2 (x 2) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 2 by
    rw [a_add]; omega
  token_there 2
  route_token 2 skip

set_option maxHeartbeats 4000000 in
theorem lookG3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 3).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2526 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 3 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2495 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 3 (x 3) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 3 by
    rw [a_add]; omega
  token_there 3
  route_token 3 skip

set_option maxHeartbeats 4000000 in
theorem lookG4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 4).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2557 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt), (1586, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 4 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2526 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 4 (x 4) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 896 by
    rw [a_add]; omega
  token_there 4
  route_token 4 skip

set_option maxHeartbeats 4000000 in
theorem lookG5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 5).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2588 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt), (1586, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 5 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2557 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt), (1586, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 5 (x 5) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 5 by
    rw [a_add]; omega
  token_there 5
  route_token 5 skip

set_option maxHeartbeats 4000000 in
theorem lookG6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 6).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2619 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt), (1586, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 6 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2588 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt), (1586, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 6 (x 6) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 6 by
    rw [a_add]; omega
  token_there 6
  route_token 6 skip

set_option maxHeartbeats 4000000 in
theorem lookG7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 7).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t cw N 2900 m ([] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 7 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2619 m ([(1512, null Arr.indexAt), (1516, null Arr.tokenAt), (1586, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 7 (x 7) K) := by
  token_there 7
  route_token 7 skip

set_option maxHeartbeats 4000000 in
theorem lookH0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 0).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2684 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 0 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2650 m ([(1496, 1024 * b + t.2.val)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 0 (x 0) K) := by
  token_there 0
  route_token 0 place_there 0

set_option maxHeartbeats 4000000 in
theorem lookH1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 1).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2715 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 1 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2684 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 1 (x 1) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 1 by
    rw [a_add]; omega
  token_there 1
  route_token 1 place_there 1

set_option maxHeartbeats 4000000 in
theorem lookH2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 2).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2746 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 2 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2715 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 2 (x 2) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 2 by
    rw [a_add]; omega
  token_there 2
  route_token 2 place_there 2

set_option maxHeartbeats 4000000 in
theorem lookH3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 3).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2777 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 3 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2746 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 3 (x 3) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 3 by
    rw [a_add]; omega
  token_there 3
  route_token 3 place_there 3

set_option maxHeartbeats 4000000 in
theorem lookH4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 4).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2808 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt), (1760, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 4 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2777 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 4 (x 4) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 896 by
    rw [a_add]; omega
  token_there 4
  route_token 4 place_there 4

set_option maxHeartbeats 4000000 in
theorem lookH5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 5).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2839 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt), (1760, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 5 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2808 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt), (1760, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 5 (x 5) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 5 by
    rw [a_add]; omega
  token_there 5
  route_token 5 place_there 5

set_option maxHeartbeats 4000000 in
theorem lookH6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 6).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2870 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt), (1760, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 6 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2839 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt), (1760, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 6 (x 6) K) := by
  have ht := h.tid t
  go to 1024 * b + t.2.val + 128 * 6 by
    rw [a_add]; omega
  token_there 6
  route_token 6 place_there 6

set_option maxHeartbeats 4000000 in
theorem lookH7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hxe : (x 7).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t cw N 2900 m ([] ++ keepX k ac t b n x) K) (exit : ac ≤ tok t.2.val b 7 → Go k d t cw N 2900 m (keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2870 m ([(1687, null Arr.indexAt), (1689, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1693, null Arr.tokenAt), (1760, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 7 (x 7) K) := by
  token_there 7
  route_token 7 place_there 7

end Lachesis.Llama4RoutingNext
