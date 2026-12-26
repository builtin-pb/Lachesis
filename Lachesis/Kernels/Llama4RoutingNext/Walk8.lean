import Kernels.Llama4RoutingNext.Walk7

/-! # The places of the tokens of a block that need not be full -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

set_option maxHeartbeats 4000000 in
theorem lookG0 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 0 < n) (hj : tok t.2.val b 0 < ac) (hxe : (x 0).1 < 2 ^ 32)
    (cont : Go k d t cw N 2469 m ([(1541, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1545, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2431 m ([(1527, 1024 * b + t.2.val)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 0 (x 0) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 0 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 751 = some (x 0).1 := (lookE hn8 0 hjn).1
  have hY : (keepX k ac t b n x).lookup 758 = some (x 0).2 := (lookE hn8 0 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 0).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 0).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2439) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2447) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 0).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 0).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 0).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 0).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 0).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 0).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    go
    go to 4 * (1024 * b + t.2.val) by
      exact a_wides (by omega)
    go to Arr.placeOf.addr k + 4 * (1024 * b + t.2.val) by
      exact a_add4 (by omega)
    refine Go.bra (q := 2453) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2461) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        refine Go.bra (q := 2469) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      refine Go.bra (q := 2469) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 0) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2461) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2469) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2469) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 0) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 0).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2439) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2447) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    go
    go to 4 * (1024 * b + t.2.val) by
      exact a_wides (by omega)
    go to Arr.placeOf.addr k + 4 * (1024 * b + t.2.val) by
      exact a_add4 (by omega)
    refine Go.bra (q := 2453) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2461) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      refine Go.bra (q := 2469) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 0) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2461) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    refine Go.bra (q := 2469) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG1 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 1 < n) (hj : tok t.2.val b 1 < ac) (hxe : (x 1).1 < 2 ^ 32)
    (cont : Go k d t cw N 2506 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1577, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2472 m ([(1541, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1545, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1557, 1024 * b + t.2.val + 128)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 1 (x 1) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 128 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 764 = some (x 1).1 := (lookE hn8 1 hjn).1
  have hY : (keepX k ac t b n x).lookup 771 = some (x 1).2 := (lookE hn8 1 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 1).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 1).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2480) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2488) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 1).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 1).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 1).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 1).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 1).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 1).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2490) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2497) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        go
        refine Go.bra (q := 2506) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      go
      refine Go.bra (q := 2506) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 1) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2497) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2506) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2506) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 1) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 1).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2480) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2488) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2490) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2497) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      go
      refine Go.bra (q := 2506) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 1) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2497) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    go
    refine Go.bra (q := 2506) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG2 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 2 < n) (hj : tok t.2.val b 2 < ac) (hxe : (x 2).1 < 2 ^ 32)
    (cont : Go k d t cw N 2543 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1597, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2509 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1577, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1583, 1024 * b + t.2.val + 256)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 2 (x 2) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 256 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 777 = some (x 2).1 := (lookE hn8 2 hjn).1
  have hY : (keepX k ac t b n x).lookup 784 = some (x 2).2 := (lookE hn8 2 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 2).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 2).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2517) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2525) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 2).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 2).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 2).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 2).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 2).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 2).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    refine Go.bra (q := 2528) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2536) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        refine Go.bra (q := 2543) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      refine Go.bra (q := 2543) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 2) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2536) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      refine Go.bra (q := 2543) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    refine Go.bra (q := 2543) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 2) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 2).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2517) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2525) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2528) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2536) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      refine Go.bra (q := 2543) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 2) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2536) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    refine Go.bra (q := 2543) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG3 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 3 < n) (hj : tok t.2.val b 3 < ac) (hxe : (x 3).1 < 2 ^ 32)
    (cont : Go k d t cw N 2580 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1623, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2546 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1597, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1609, 1024 * b + t.2.val + 384)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 3 (x 3) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 384 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 790 = some (x 3).1 := (lookE hn8 3 hjn).1
  have hY : (keepX k ac t b n x).lookup 797 = some (x 3).2 := (lookE hn8 3 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 3).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 3).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2554) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2562) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 3).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 3).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 3).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 3).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 3).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 3).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2564) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2572) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        refine Go.bra (q := 2580) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      refine Go.bra (q := 2580) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 3) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2572) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2580) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2580) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 3) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 3).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2554) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2562) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2564) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2572) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      refine Go.bra (q := 2580) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 3) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2572) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    refine Go.bra (q := 2580) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG4 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 4 < n) (hj : tok t.2.val b 4 < ac) (hxe : (x 4).1 < 2 ^ 32)
    (cont : Go k d t cw N 2618 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1649, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1656, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2583 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1623, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1635, 1024 * b + t.2.val + 896)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 4 (x 4) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 512 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 851 = some (x 4).1 := (lookE hn8 4 hjn).1
  have hY : (keepX k ac t b n x).lookup 858 = some (x 4).2 := (lookE hn8 4 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 4).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 4).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2591) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2599) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 4).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 4).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 4).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 4).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 4).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 4).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    refine Go.bra (q := 2602) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2609) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        go
        refine Go.bra (q := 2618) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      go
      refine Go.bra (q := 2618) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 4) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2609) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2618) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2618) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 4) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 4).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2591) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2599) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2602) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2609) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      go
      refine Go.bra (q := 2618) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 4) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2609) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    go
    refine Go.bra (q := 2618) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG5 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 5 < n) (hj : tok t.2.val b 5 < ac) (hxe : (x 5).1 < 2 ^ 32)
    (cont : Go k d t cw N 2654 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1676, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2621 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1649, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1656, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1662, 1024 * b + t.2.val + 640)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 5 (x 5) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 640 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 864 = some (x 5).1 := (lookE hn8 5 hjn).1
  have hY : (keepX k ac t b n x).lookup 871 = some (x 5).2 := (lookE hn8 5 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 5).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 5).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2629) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2637) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 5).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 5).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 5).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 5).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 5).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 5).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2639) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2647) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        refine Go.bra (q := 2654) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      refine Go.bra (q := 2654) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 5) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2647) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      refine Go.bra (q := 2654) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    refine Go.bra (q := 2654) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 5) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 5).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2629) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2637) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2639) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2647) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      refine Go.bra (q := 2654) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 5) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2647) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    refine Go.bra (q := 2654) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG6 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 6 < n) (hj : tok t.2.val b 6 < ac) (hxe : (x 6).1 < 2 ^ 32)
    (cont : Go k d t cw N 2692 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1701, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1708, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2657 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1676, ind (Arr.indexAt.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1687, 1024 * b + t.2.val + 768)] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 6 (x 6) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 768 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 877 = some (x 6).1 := (lookE hn8 6 hjn).1
  have hY : (keepX k ac t b n x).lookup 884 = some (x 6).2 := (lookE hn8 6 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 6).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 6).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2665) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2673) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 6).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 6).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 6).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 6).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 6).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 6).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    go
    refine Go.bra (q := 2676) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2683) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        go
        go
        refine Go.bra (q := 2692) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      go
      go
      refine Go.bra (q := 2692) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 6) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2683) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2692) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2692) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 6) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 6).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2665) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2673) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    go
    refine Go.bra (q := 2676) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      refine Go.bra (q := 2683) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      go
      go
      refine Go.bra (q := 2692) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 6) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    refine Go.bra (q := 2683) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    go
    go
    refine Go.bra (q := 2692) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

set_option maxHeartbeats 4000000 in
theorem lookG7 (h : Setup k d) {it b n m N : Nat} {x : Eight} {K : Tree} (hn8 : n ≤ 8) (hjn : 7 < n) (hj : tok t.2.val b 7 < ac) (hxe : (x 7).1 < 2 ^ 32)
    (cont : Go k d t cw N 2727 m ([] ++ keepX k ac t b n x) K) :
    Go k d t cw (N + 60) 2694 m ([(1544, Arr.placeOf.addr k + 4 * (1024 * b + t.2.val)), (1635, 1024 * b + t.2.val + 896), (1701, ind (Arr.placeOf.addr k % 2 ^ 64 = 0 % 2 ^ 64)), (1708, ind (Arr.tokenAt.addr k % 2 ^ 64 = 0 % 2 ^ 64))] ++ keepX k ac t b n x) (look k ac t.1.val t.2.val it b 7 (x 7) K) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hP := h.host.places_lt
  have hE := h.host.experts_
  have hT0 := h.host.tokens_
  have hTP := h.host.tokens_le
  have hk : 1024 * b + t.2.val + 896 < ac := by unfold tok at hj; omega
  have hX : (keepX k ac t b n x).lookup 890 = some (x 7).1 := (lookE hn8 7 hjn).1
  have hY : (keepX k ac t b n x).lookup 897 = some (x 7).2 := (lookE hn8 7 hjn).2
  have he := hxe
  have apl : Arr.placeOf.addr k + 4 * tokens k ≤ 2 ^ 64 := by
    by_cases hz : Arr.placeOf.addr k = 0
    · rw [hz]; omega
    · exact h.addr_le hz
  rw [look, ite_eq_left hj]
  by_cases hl : Local k (x 7).1
  · have hlt := hl.lt h.host
    refine Go.yes hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 7).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2702) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact ((outRange h.host he).1 hq hl).elim
    go to 0 by
      exact and_zero _
    go
    go
    go
    refine Go.bra (q := 2710) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; exact (hq trivial).elim
    refine Go.aluTo (w := 4 * (x 7).1) h rfl rfl (vals2 hX rfl) rfl rfl (a_shl2 (by omega)) ?_
    go
    go to 2048 + 4 * (x 7).1 by
      rw [a_add]; omega
    refine Go.ld h rfl rfl rfl (h.shAt t (v := tileVar) (by simp) (i := (x 7).1) (by change _ < 512; omega) (disp32 (b := 2048 + 4 * (x 7).1) (by omega) (by omega))) fun v => ?_
    simp only [List.headD_cons]
    refine Go.aluTo (w := (v + (x 7).2) % 2 ^ 32) h rfl rfl (vals2 rfl hY) rfl rfl (a_add _ _) ?_
    generalize hpe : (v + (x 7).2) % 2 ^ 32 = p
    have hp32 : p < 2 ^ 32 := by omega
    refine Go.bra (q := 2712) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2720) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        go
        go
        refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
          exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
        rw [ind_eq] at hq
        have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
        have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
        have ax := h.addr_le hn
        have lx : Arr.tokenAt.len k = places k := rfl
        go to 4 * p by
          exact a_wides (by omega)
        go to Arr.tokenAt.addr k + 4 * p by
          exact a_add4 (by omega)
        refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
        refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.indexAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.indexAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
      go
      go
      refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 7) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) (Nat.mod_eq_of_lt hp32) (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2720) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have si : ¬(Arr.indexAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      go
      go
      refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
        exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
      rw [ind_eq] at hq
      have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
      have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
      have ax := h.addr_le hn
      have lx : Arr.tokenAt.len k = places k := rfl
      go to 4 * p by
        exact a_wides (by omega)
      go to Arr.tokenAt.addr k + 4 * p by
        exact a_add4 (by omega)
      refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
      refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.indexAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.indexAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.indexAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.stWord h .indexAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inl ⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have st : ¬(Arr.tokenAt.addr k ≠ 0 ∧ p < places k) := out_of (n := places k) h rfl hp32 (by omega) (ind_ne.1 hq)
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    rw [ind_eq] at hq
    have hn : Arr.tokenAt.addr k ≠ 0 := by intro e; rw [e] at hq; exact hq (.inl (.inr rfl))
    have hpl : p < places k := by by_contra hn; exact hq (.inr (by omega))
    have ax := h.addr_le hn
    have lx : Arr.tokenAt.len k = places k := rfl
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    refine Go.aluTo h rfl rfl rfl rfl (div_ok (by decide)) (div_tok (by omega)) ?_
    refine Go.stWord h .tokenAt p rfl rfl rfl rfl hn hpl (fun _ => disp64 (by omega) (by omega)) (u := tok t.2.val b 7) (by unfold tok; omega) (.inr ⟨p, rfl, hpl, .inr ⟨hn, rfl⟩, rfl⟩) ?_
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
  · refine Go.no hl ?_
    refine Go.aluTo (w := ofInt 32 (((x 7).1 : Int) - start k)) h rfl rfl (vals2 hX rfl) rfl rfl (a_sub _ _) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2702) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq ((outRange h.host he).2 hl)).elim
    go
    go to ind True by
      rfl
    refine Go.bra (q := 2710) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq trivial).elim
    refine Go.bra (q := 2712) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have sp : Arr.placeOf.addr k = 0 := null_of (n := tokens k) h rfl (by omega) (ind_ne.1 hq)
      go
      go
      go
      go
      refine Go.bra (q := 2720) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      go
      go
      refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      swap
      · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
      exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)
    have hn : Arr.placeOf.addr k ≠ 0 := by intro e; rw [ind_eq, e] at hq; exact hq rfl
    refine Go.stWord h .placeOf (tok t.2.val b 7) rfl rfl rfl rfl hn (hj.trans_le hac) (fun _ => disp64 (by unfold tok; omega) (by omega)) rfl (.inl ⟨⟨hn, rfl⟩, rfl⟩) ?_
    go
    go
    go
    go
    refine Go.bra (q := 2720) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    go
    go
    refine Go.bra (q := 2727) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    swap
    · rw [ind_eq] at hq; exact (hq (.inl (.inl trivial))).elim
    exact Go.over (tl := keepX k ac t b n x) (cont.leave (by token_left)) (by omega) (by over) lookX (by stay)

end Lachesis.Llama4RoutingNext
