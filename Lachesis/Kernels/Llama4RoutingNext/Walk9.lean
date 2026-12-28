import Kernels.Llama4RoutingNext.Walk8

/-! # The loop over the blocks, and the thread whole -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

/-- The places of a full block's tokens. -/
theorem looksFull (h : Setup k d) {it b m N : Nat} {x : Eight} {K : Tree} (hb : tok t.2.val b 7 < ac) (hx : ∀ j, (x j).1 < 2 ^ 32)
    (cont : Go k d t cw N 2900 m (keepX k ac t b 8 x) K) : Go k d t cw (N + 480) 2142 m (keepX k ac t b 8 x) (looks k ac t.1.val t.2.val it b x K) := by
  have hj (j : Nat) (hj : j ≤ 7) : tok t.2.val b j < ac := lt_of_le_of_lt (by unfold tok; omega) hb
  unfold looks
  refine Go.mono (n := N + 60 + 60 + 60 + 60 + 60 + 60 + 60 + 60) ?_ (by omega)
  exact (lookF0 h le_rfl (by decide) (hj 0 (by decide)) (hx 0)
    (lookF1 h le_rfl (by decide) (hj 1 (by decide)) (hx 1)
    (lookF2 h le_rfl (by decide) (hj 2 (by decide)) (hx 2)
    (lookF3 h le_rfl (by decide) (hj 3 (by decide)) (hx 3)
    (lookF4 h le_rfl (by decide) (hj 4 (by decide)) (hx 4)
    (lookF5 h le_rfl (by decide) (hj 5 (by decide)) (hx 5)
    (lookF6 h le_rfl (by decide) (hj 6 (by decide)) (hx 6)
    (lookF7 h le_rfl (by decide) (hj 7 (by decide)) (hx 7) cont))))))))

set_option hygiene false in
/-- No token comes after the last. -/
macro "token_past" : tactic => `(tactic| (
  repeat (rw [look_skip]; swap; · unfold tok at *; omega)
  exact cont.mono (by omega)))

/-- The places of the last block's tokens. -/
theorem looksLast (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < 2 ^ 21) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hx : ∀ j, (x j).1 < 2 ^ 32)
    (cont : Go k d t cw N 2900 m (keepX k ac t b n x) K) : Go k d t cw (N + 490) 2398 m (keepX k ac t b n x) (looks k ac t.1.val t.2.val it b x K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  unfold looks
  refine Go.mono (n := N + 60 + 60 + 60 + 60 + 60 + 60 + 60 + 60 + 3) ?_ (by omega)
  go
  go to 1024 * b + t.2.val by
    rw [a_add]; omega
  refine Go.bra h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, h.null] at hq
    exact Go.over (tl := keepX k ac t b n x) (lookH0 h hb hn8 hn (hx 0) hq
    (lookH1 h hb hn8 hn (hx 1) hq
    (lookH2 h hb hn8 hn (hx 2) hq
    (lookH3 h hb hn8 hn (hx 3) hq
    (lookH4 h hb hn8 hn (hx 4) hq
    (lookH5 h hb hn8 hn (hx 5) hq
    (lookH6 h hb hn8 hn (hx 6) hq
    (lookH7 h hb hn8 hn (hx 7) hq cont fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) le_rfl (by over) lookX (by stay)
  · rw [ind_eq, not_not, h.null] at hq
    exact Go.over (tl := keepX k ac t b n x) (lookG0 h hb hn8 hn (hx 0) hq
    (lookG1 h hb hn8 hn (hx 1) hq
    (lookG2 h hb hn8 hn (hx 2) hq
    (lookG3 h hb hn8 hn (hx 3) hq
    (lookG4 h hb hn8 hn (hx 4) hq
    (lookG5 h hb hn8 hn (hx 5) hq
    (lookG6 h hb hn8 hn (hx 6) hq
    (lookG7 h hb hn8 hn (hx 7) hq cont fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) fun hj => by token_past) le_rfl (by over) lookX (by stay)

/-- The tallies, and the tokens' places. -/
theorem walkL (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hb : b < blocks ac) (hn8 : n ≤ 8) (hn : ∀ j < 8, j < n ↔ tok t.2.val b j < ac) (hx : ∀ j, (x j).1 < 2 ^ 32)
    (cont : Go k d t cw N 2900 (m + 2) (keepX k ac t b n x) K) :
    Go k d t cw (N + 700) 2125 m (keepX k ac t b n x) (.act (base it + 19) (.bar 2126) fun _ => tally k t.1.val t.2.val it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac t.1.val t.2.val it b x K) := by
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
    refine Go.bra (q := 2398) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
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
  refine Go.ld h rfl rfl rfl (h.shAt t (v := countVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (disp32 (b := 1536 + 4 * t.2.val) (by omega) (by omega))) fun v => ?_
  simp only [List.headD_cons]
  refine Go.atom h rfl rfl rfl rfl (h.wordAt t (x := .counts) hc (i := experts k + t.2.val) (by omega) (fun _ => disp64 (by omega) (by omega))) rfl fun g => ?_
  go to 4 * t.2.val by
    exact a_shl2 (by omega)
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
