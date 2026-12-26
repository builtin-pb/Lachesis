import Kernels.Llama4RoutingNext.Walk8

/-! # The loop over the blocks, and the thread whole -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

/-- The places of a full block's tokens. -/
theorem looksFull (h : Setup k d) {it b m N : Nat} {x : Eight} {K : Tree} (hb : tok t.2.val b 7 < ac) (hx : ∀ j, (x j).1 < 2 ^ 32)
    (cont : Go k d t cw N 2727 m (keepX k ac t b 8 x) K) : Go k d t cw (N + 480) 2142 m (keepX k ac t b 8 x) (looks k ac t.1.val t.2.val it b x K) := by
  have hj (j : Nat) (hj : j ≤ 7) : tok t.2.val b j < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  unfold looks
  refine Go.mono (n := N + 60 + 60 + 60 + 60 + 60 + 60 + 60 + 60) ?_ (by omega)
  exact (lookF0 h le_rfl (by decide) (hj 0 (by decide)) (hx 0) (lookF1 h le_rfl (by decide) (hj 1 (by decide)) (hx 1) (lookF2 h le_rfl (by decide) (hj 2 (by decide)) (hx 2) (lookF3 h le_rfl (by decide) (hj 3 (by decide)) (hx 3) (lookF4 h le_rfl (by decide) (hj 4 (by decide)) (hx 4) (lookF5 h le_rfl (by decide) (hj 5 (by decide)) (hx 5) (lookF6 h le_rfl (by decide) (hj 6 (by decide)) (hx 6) (lookF7 h le_rfl (by decide) (hj 7 (by decide)) (hx 7) cont))))))))

set_option maxHeartbeats 4000000 in
/-- The places of the last block's tokens. -/
theorem looksLast (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hx : ∀ j, (x j).1 < 2 ^ 32)
    (cont : Go k d t cw N 2727 m (keepX k ac t b n x) K) : Go k d t cw (N + 600) 2427 m (keepX k ac t b n x) (looks k ac t.1.val t.2.val it b x K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have s7 : Go k d t cw (N + 65) 2692 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1701, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1708, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 7 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG7 h hn8 ((hn 7 (by decide)).2 hj) hj (hx 7) cont) (by omega) (by over) lookX (by stay)
  have s6 : Go k d t cw (N + 130) 2654 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1676, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 6 (x 6) <| look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go to 1024 * b + t.2.val + 768 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 6 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG6 h hn8 ((hn 6 (by decide)).2 hj) hj (hx 6) s7) (by omega) (by over) lookX (by stay)
  have s5 : Go k d t cw (N + 195) 2618 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1649, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1656, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 5 (x 5) <| look k ac t.1.val t.2.val it b 6 (x 6) <| look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go to 1024 * b + t.2.val + 640 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 5) (by unfold tok; omega), look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 5 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG5 h hn8 ((hn 5 (by decide)).2 hj) hj (hx 5) s6) (by omega) (by over) lookX (by stay)
  have s4 : Go k d t cw (N + 260) 2580 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1623, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 4 (x 4) <| look k ac t.1.val t.2.val it b 5 (x 5) <| look k ac t.1.val t.2.val it b 6 (x 6) <| look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go to 1024 * b + t.2.val + 896 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 4) (by unfold tok; omega), look_skip (j := 5) (by unfold tok; omega), look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 4 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG4 h hn8 ((hn 4 (by decide)).2 hj) hj (hx 4) s5) (by omega) (by over) lookX (by stay)
  have s3 : Go k d t cw (N + 325) 2543 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1597, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 3 (x 3) <| look k ac t.1.val t.2.val it b 4 (x 4) <| look k ac t.1.val t.2.val it b 5 (x 5) <| look k ac t.1.val t.2.val it b 6 (x 6) <| look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go to 1024 * b + t.2.val + 384 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 3) (by unfold tok; omega), look_skip (j := 4) (by unfold tok; omega), look_skip (j := 5) (by unfold tok; omega), look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 3 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG3 h hn8 ((hn 3 (by decide)).2 hj) hj (hx 3) s4) (by omega) (by over) lookX (by stay)
  have s2 : Go k d t cw (N + 390) 2506 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1577, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 2 (x 2) <| look k ac t.1.val t.2.val it b 3 (x 3) <| look k ac t.1.val t.2.val it b 4 (x 4) <| look k ac t.1.val t.2.val it b 5 (x 5) <| look k ac t.1.val t.2.val it b 6 (x 6) <| look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go to 1024 * b + t.2.val + 256 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 2) (by unfold tok; omega), look_skip (j := 3) (by unfold tok; omega), look_skip (j := 4) (by unfold tok; omega), look_skip (j := 5) (by unfold tok; omega), look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 2 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG2 h hn8 ((hn 2 (by decide)).2 hj) hj (hx 2) s3) (by omega) (by over) lookX (by stay)
  have s1 : Go k d t cw (N + 455) 2469 m ([(1541, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1545, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 1 (x 1) <| look k ac t.1.val t.2.val it b 2 (x 2) <| look k ac t.1.val t.2.val it b 3 (x 3) <| look k ac t.1.val t.2.val it b 4 (x 4) <| look k ac t.1.val t.2.val it b 5 (x 5) <| look k ac t.1.val t.2.val it b 6 (x 6) <| look k ac t.1.val t.2.val it b 7 (x 7) <| K) := by
    go to 1024 * b + t.2.val + 128 by
      rw [a_add]; omega
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      rw [look_skip (j := 1) (by unfold tok; omega), look_skip (j := 2) (by unfold tok; omega), look_skip (j := 3) (by unfold tok; omega), look_skip (j := 4) (by unfold tok; omega), look_skip (j := 5) (by unfold tok; omega), look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
      exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial
    rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 1 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG1 h hn8 ((hn 1 (by decide)).2 hj) hj (hx 1) s2) (by omega) (by over) lookX (by stay)
  unfold looks
  go to 1024 * b + t.2.val by
    rw [a_add]; omega
  go
  refine Go.bra (q := 2431) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hj : tok t.2.val b 0 < ac := by unfold tok; omega
    exact Go.over (tl := keepX k ac t b n x) (lookG0 h hn8 ((hn 0 (by decide)).2 hj) hj (hx 0) s1) (by omega) (by over) lookX (by stay)
  rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
  refine Go.jump h rfl rfl ?_
  rw [look_skip (j := 0) (by unfold tok; omega), look_skip (j := 1) (by unfold tok; omega), look_skip (j := 2) (by unfold tok; omega), look_skip (j := 3) (by unfold tok; omega), look_skip (j := 4) (by unfold tok; omega), look_skip (j := 5) (by unfold tok; omega), look_skip (j := 6) (by unfold tok; omega), look_skip (j := 7) (by unfold tok; omega)]
  exact Go.over (C := []) (tl := keepX k ac t b n x) cont (by omega) (by over) lookX trivial

/-- The tallies, and the tokens' places. -/
theorem walkL (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < blocks ac) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hx : ∀ j, (x j).1 < 2 ^ 32)
    (cont : Go k d t cw N 2727 (m + 2) (keepX k ac t b n x) K) :
    Go k d t cw (N + 700) 2123 m (keepX k ac t b n x) (.act (base it + 19) (.bar 2124) fun _ => tally k t.1.val t.2.val it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac t.1.val t.2.val it b x K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hE := h.host.experts_
  have hB := h.host.blocks_le ac
  have after : Go k d t cw (N + 610) 2138 (m + 1) (keepX k ac t b n x) (.act (base it + 24) (.bar 2140) fun _ => looks k ac t.1.val t.2.val it b x K) := by
    go to blocks ac - 1 by
      rw [a_add]; omega
    go
    refine Go.bar h rfl rfl ?_
    refine Go.bra (q := 2427) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · exact Go.over (C := []) (tl := keepX k ac t b n x) (looksLast h (by omega) hn8 hn hx cont) (by omega) (by over) lookX trivial
    · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      have h7 : tok t.2.val b 7 < ac := by unfold tok; omega
      obtain rfl : n = 8 := by have := (hn 7 (by decide)).2 h7; omega
      exact Go.over (C := []) (tl := keepX k ac t b 8 x) (looksFull h h7 hx cont) (by omega) (by over) lookX trivial
  go to ind (experts k ≤ t.2.val) by
    exact a_ges' (by omega) (by omega)
  refine Go.bar h rfl rfl ?_
  unfold tally
  refine Go.bra (q := 2138) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    refine Go.no (by omega) ?_
    exact Go.over (C := []) (tl := keepX k ac t b n x) after (by omega) (by over) lookX trivial
  rw [ind_eq] at hq
  refine Go.yes (by omega) ?_
  have hc : Arr.counts.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lc : Arr.counts.len k = 2 * experts k := rfl
  have aac := h.addr_le hc
  go to 4 * t.2.val by
    exact a_shl2 (by omega)
  go
  go to 1536 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.ld h rfl rfl rfl (h.shAt t (v := countVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (disp32 (b := 1536 + 4 * t.2.val) (by omega) (by omega))) fun v => ?_
  simp only [List.headD_cons]
  refine Go.atom h rfl rfl rfl rfl (h.wordAt t (x := .counts) hc (i := experts k + t.2.val) (by omega) (fun _ => disp64 (by omega) (by omega))) rfl fun g => ?_
  go
  go to 1024 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.ld h rfl rfl rfl (h.shAt t (v := offsetVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (disp32 (b := 1024 + 4 * t.2.val) (by omega) (by omega))) fun o => ?_
  simp only [List.headD_cons]
  go 2
  go to 2048 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.st h rfl rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * t.2.val) (by omega) (by omega))) (Nat.mod_mod _ _) ?_
  exact Go.over (C := []) (tl := keepX k ac t b n x) after (by omega) (by over) lookX trivial

end Lachesis.Llama4RoutingNext
