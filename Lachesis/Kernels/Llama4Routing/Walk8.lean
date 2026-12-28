import Kernels.Llama4Routing.Walk7

/-! # The places of the tokens of a block that need not be full

The kernel tells two ways apart, whether the tokens' places are asked for or not. -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

local notation "null " x:max => ind (Arr.addr k x % 2 ^ 64 = 0 % 2 ^ 64)

set_option hygiene false in
/-- The thread is done with a block at its first token past the last. -/
macro "token_there" j:num : tactic => `(tactic| (
  have ht := h.tid t
  have hN := h.host.tokens_lt
  try
    go to 1024 * b + t.2.val + 128 * $j by
      rw [a_add]; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    rw [look_skip (by unfold tok; omega)]
    exact Go.over (C := []) (tl := keepX k t b n x) (exit (by unfold tok; omega)) (by omega) (by over) lookX trivial
  rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
  have hk : 1024 * b + t.2.val + 128 * $j < tokens k := by omega
  have hj : tok t.2.val b $j < tokens k := by unfold tok; omega
  have hjn := (hn $j (by decide)).2 hj))

set_option hygiene false in
/-- The token's place, or -1, which is asked for. -/
macro "place_there" j:num : tactic => `(tactic| (
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := h.addr_le hn0
  have hn := hn0
  place_at
  place_store $j))

set_option maxHeartbeats 4000000 in
theorem lookG0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 0).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1559 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 0 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1528 m ([(1095, 1024 * b + t.2.val)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 0 (x 0) K) := by
  token_there 0
  route_token 0 skip

set_option maxHeartbeats 4000000 in
theorem lookG1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 1).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1589 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 1 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1559 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 1 (x 1) K) := by
  token_there 1
  route_token 1 skip

set_option maxHeartbeats 4000000 in
theorem lookG2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 2).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1619 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 2 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1589 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 2 (x 2) K) := by
  token_there 2
  route_token 2 skip

set_option maxHeartbeats 4000000 in
theorem lookG3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 3).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1649 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 3 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1619 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 3 (x 3) K) := by
  token_there 3
  route_token 3 skip

set_option maxHeartbeats 4000000 in
theorem lookG4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 4).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1679 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 4 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1649 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 4 (x 4) K) := by
  token_there 4
  route_token 4 skip

set_option maxHeartbeats 4000000 in
theorem lookG5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 5).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1709 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 5 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1679 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 5 (x 5) K) := by
  token_there 5
  route_token 5 skip

set_option maxHeartbeats 4000000 in
theorem lookG6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 6).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 1739 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 6 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1709 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 6 (x 6) K) := by
  token_there 6
  route_token 6 skip

set_option maxHeartbeats 4000000 in
theorem lookG7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 7).1 < 2 ^ 32) (sp : Arr.placeOf.addr k = 0)
    (next : Go k d t N 2011 m ([] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 7 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1739 m ([(1112, null Arr.indexAt), (1116, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 7 (x 7) K) := by
  token_there 7
  route_token 7 skip

set_option maxHeartbeats 4000000 in
theorem lookH0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 0).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1802 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 0 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1769 m ([(1095, 1024 * b + t.2.val)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 0 (x 0) K) := by
  token_there 0
  route_token 0 place_there 0

set_option maxHeartbeats 4000000 in
theorem lookH1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 1).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1832 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 1 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1802 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 1 (x 1) K) := by
  token_there 1
  route_token 1 place_there 1

set_option maxHeartbeats 4000000 in
theorem lookH2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 2).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1862 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 2 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1832 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 2 (x 2) K) := by
  token_there 2
  route_token 2 place_there 2

set_option maxHeartbeats 4000000 in
theorem lookH3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 3).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1892 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 3 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1862 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 3 (x 3) K) := by
  token_there 3
  route_token 3 place_there 3

set_option maxHeartbeats 4000000 in
theorem lookH4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 4).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1922 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 4 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1892 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 4 (x 4) K) := by
  token_there 4
  route_token 4 place_there 4

set_option maxHeartbeats 4000000 in
theorem lookH5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 5).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1952 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 5 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1922 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 5 (x 5) K) := by
  token_there 5
  route_token 5 place_there 5

set_option maxHeartbeats 4000000 in
theorem lookH6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 6).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 1982 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 6 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1952 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 6 (x 6) K) := by
  token_there 6
  route_token 6 place_there 6

set_option maxHeartbeats 4000000 in
theorem lookH7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < tokens k) (hxe : (x 7).1 < 2 ^ 32) (hn0 : Arr.placeOf.addr k ≠ 0)
    (next : Go k d t N 2011 m ([] ++ keepX k t b n x) K) (exit : tokens k ≤ tok t.2.val b 7 → Go k d t N 2011 m (keepX k t b n x) K) :
    Go k d t (N + 60) 1982 m ([(1295, null Arr.indexAt), (1297, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1301, null Arr.tokenAt)] ++ keepX k t b n x) (look k t.1.val t.2.val it b 7 (x 7) K) := by
  token_there 7
  route_token 7 place_there 7

end Lachesis.Llama4Routing
