import Kernels.Llama4RoutingNext.Walk9

/-! # The thread follows its tree -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

/-- After the last block: a test of the flag of an early start, which the text does nothing with, and the exit. -/
theorem walkOut (h : Setup k d) {it m v : Nat} {b : Regs} (hf : b.lookup 9 = some v) : Go k d t cw 10 2907 m b (last k it) := by
  refine Go.alu (o := .setp .eq 16 false) (ns := [v, 0]) h rfl rfl (vals2 hf rfl) rfl rfl fun u _ => ?_
  unfold last
  refine Go.bra (q := 2909) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · exact Go.exit h rfl rfl
  · exact Go.exit h rfl rfl

theorem walkEnd (h : Setup k d) {it m : Nat} {b : Regs} (hf : b.lookup 4 = some 262144) : Go k d t cw 20 2906 m b (last k it) := by
  refine Go.arg (addr := 262144 + 0) h 0 rfl rfl ?_ rfl (by decide) ?_
  · simp only [opd, hf]; rfl
  exact (walkOut h rfl).mono (by omega)

theorem walkLoop (h : Setup k d) : ∀ n it : Nat, n + it = blocks ac → t.1.val + it * k.grid.1 < blocks ac → ∀ m, Go k d t cw (n * 1500 + 40) 1340 m (keepB k ac t (t.1.val + it * k.grid.1)) (loop k ac t.1.val t.2.val n it) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hE := h.host.experts_
  have hB := h.host.blocks_le ac
  have hc := h.cta t
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  intro n
  induction n with
  | zero =>
    intro it hn hb
    have : it ≤ it * k.grid.1 := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hc)
    omega
  | succ n ih =>
    intro it hn hb m
    have hs : t.1.val + (it + 1) * k.grid.1 = t.1.val + it * k.grid.1 + k.grid.1 := by rw [Nat.succ_mul, Nat.add_assoc]
    have ih := ih (it + 1) (by omega)
    rw [hs] at ih
    have hu : loop k ac t.1.val t.2.val (n + 1) it = iter k ac t.1.val t.2.val it (t.1.val + it * k.grid.1) (loop k ac t.1.val t.2.val n (it + 1)) := by rw [loop, ite_eq_left hb]
    rw [hu]
    have hl : ¬t.1.val + it * k.grid.1 + k.grid.1 < blocks ac → loop k ac t.1.val t.2.val n (it + 1) = last k (it + 1) := by
      intro hq
      cases n with
      | zero => rfl
      | succ n => rw [loop, ite_eq_right (by rw [hs]; exact hq)]
    clear hu hs hn
    revert ih hl
    generalize loop k ac t.1.val t.2.val n (it + 1) = R
    generalize t.1.val + it * k.grid.1 = b at hb ⊢
    intro ih hl
    obtain ⟨N, hN'⟩ : ∃ N, N = n * 1500 + 40 := ⟨_, rfl⟩
    have back (m : Nat) (n : Nat) (x : Eight) : Go k d t cw (N + 30) 2900 m (keepX k ac t b n x) R := by
      go to b + k.grid.1 by
        rw [a_add]; omega
      go to 1024 * k.grid.1 by
        change (k.grid.1 <<< 10) % 2 ^ 32 = _
        rw [Nat.shiftLeft_eq]; omega
      go to 1024 * (b + k.grid.1) + t.2.val + 512 by
        rw [a_add]; omega
      go to 1024 * (b + k.grid.1) + 512 by
        rw [a_add]; omega
      go
      refine Go.bra (q := 1340) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
        exact (ih hq m).close (by omega) (by stay)
      · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
        rw [hl hq]
        exact (walkEnd h rfl).mono (by omega)
    have bd (m : Nat) : Go k d t cw (N + 1300) 1343 m (keepB k ac t b) (body k ac t.1.val t.2.val it b R) := by
      have mid (m : Nat) : Go k d t cw (N + 1290) 1346 m (keepB k ac t b) (.act (base it + 2) (.bar 1346) fun _ => ticks k ac t.1.val t.2.val it b fun x => .act (base it + 19) (.bar 2126) fun _ => tally k t.1.val t.2.val it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac t.1.val t.2.val it b x R) := by
        refine Go.bar h rfl rfl ?_
        go to blocks ac - 1 by
          rw [a_add]; omega
        go
        refine Go.bra (q := 1421) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
          exact (ticks8 h (by unfold tok; omega) fun n hn8 hn x hx => walkL h hb hn8 hn hx (back _ n x)).close (by omega) (by stay)
        · exact (ticksLast h (by omega) fun n hn8 hn x hx => walkL h hb hn8 hn hx (back _ n x)).close (by omega) (by stay)
      go to ind (experts k ≤ t.2.val) by
        exact a_ges' (by omega) (by omega)
      unfold body clear
      refine Go.bra (q := 1346) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne] at hq
        refine Go.no (by omega) ?_
        exact (mid m).close (by omega) (by stay)
      · rw [ind_eq] at hq
        refine Go.yes (by omega) ?_
        refine Go.st h rfl rfl rfl rfl (h.shAt t (v := countVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (disp32 (b := 1536 + 4 * t.2.val) (by omega) (by omega))) rfl ?_
        exact (mid m).close (by omega) (by stay)
    refine Go.mono (n := N + 1300 + 10) ?_ (by omega)
    go
    unfold iter
    refine Go.bra (q := 1343) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      refine Go.yes (by omega) ?_
      exact (bd m).close (by omega) (by stay)
    · rw [ind_eq] at hq
      refine Go.no (by omega) ?_
      refine Go.bar h rfl rfl ?_
      exact (bd _).close (by omega) (by stay)

theorem walkM (h : Setup k d) {m : Nat} : Go k d t cw (blocks ac * 1500 + 90) 1311 m (keep3 k ac t) (loop k ac t.1.val t.2.val (blocks ac) 0) := by
  have ht := h.tid t
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hE := h.host.experts_
  have hB := h.host.blocks_le ac
  have hc := h.cta t
  have hG := h.host.grid1
  have hL := h.host.locals_
  have cx : Arr.counts.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lx : Arr.counts.len k = 2 * experts k := rfl
  have ax := h.addr_le cx
  refine Go.mono (n := blocks ac * 1500 + 40 + 45) ?_ (by omega)
  obtain ⟨N, hN'⟩ : ∃ N, N = blocks ac * 1500 + 40 := ⟨_, rfl⟩
  rw [← hN']
  go
  have hb : blocks ac ≤ blocks (tokens k) := by unfold blocks; omega
  refine Go.bra (q := 2907) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hl : loop k ac t.1.val t.2.val (blocks ac) 0 = last k 0 := by
      have : ∀ n, loop k ac t.1.val t.2.val n 0 = last k 0
        | 0 => rfl
        | n + 1 => by rw [loop, ite_eq_right (by omega)]
      exact this _
    rw [hl]
    exact (walkOut h (v := par k 0 1) rfl).mono (by omega)
  rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
  go
  go to 1536 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.arg2 h 128 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.stride]
  go to locals k by
    change (par k 132 4 <<< 0) % 2 ^ 32 = _
    rw [Nat.shiftLeft_zero, show par k 132 4 = locals k by unfold locals; rfl]; omega
  refine Go.arg h 80 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.ids]
  refine Go.arg h 184 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 124 rfl rfl rfl rfl (by decide) ?_
  rw [show par k 124 4 = start k by unfold start; rfl]
  go
  refine Go.aluTo (w := 4294967295) h rfl rfl rfl rfl rfl (by rfl) ?_
  refine Go.aluTo (w := 0) h rfl rfl rfl rfl rfl (by rfl) ?_
  refine Go.arg h 8 rfl rfl rfl rfl (by decide) ?_
  go
  go to experts k + t.2.val by
    rw [a_add]; omega
  go to 4 * (experts k + t.2.val) by
    exact a_wides (by omega)
  go
  go to places k - 1 by
    have := h.host.places_lt; have := h.host.tokens_le
    rw [a_mad, places_eq]; omega
  refine Go.arg h 24 rfl rfl rfl rfl (by decide) ?_
  refine Go.arg h 32 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 40 rfl rfl rfl rfl (by decide) ?_
  go 2
  go to 1024 * t.1.val by
    change (t.1.val <<< 10) % 2 ^ 32 = _
    rw [Nat.shiftLeft_eq]; omega
  go to 1024 * t.1.val + t.2.val by
    change (t.2.val ||| 1024 * t.1.val) % 2 ^ 32 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 10) (b := t.2.val) (by omega) t.1.val
    rw [Nat.or_comm, show 1024 * t.1.val = 2 ^ 10 * t.1.val by rfl, ← this]; omega
  go to 1024 * t.1.val + t.2.val + 512 by
    rw [a_add]; omega
  go to 1024 * t.1.val + 512 by
    change (1024 * t.1.val ||| 512) % 2 ^ 32 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 10) (b := 512) (by omega) t.1.val
    rw [show 1024 * t.1.val = 2 ^ 10 * t.1.val by rfl, ← this]; omega
  have := walkLoop (t := t) (cw := cw) h (blocks ac) 0 (Nat.add_zero _) (by omega) m
  simp only [Nat.zero_mul, Nat.add_zero] at this
  exact this.close (by omega) (by stay)

/-- The steps of a thread, at most. -/
def steps (k : KLaunch) : Nat := blocks (tokens k) * 1500 + tilesMost k * (400 + 40 * tile k) + 1000

omit hac in
/-- **The thread follows its tree**, whatever its loads return: the tree of the count that it loaded. -/
theorem follows (h : Setup k d) (t : Thread k) (cw : Nat) : Sim k (env k d t) (Ok k d t cw) (steps k) (env k d t).start (thread k (countOf k cw) t.1.val t.2.val) := by
  have hac : Fact (countOf k cw ≤ tokens k) := ⟨countOf_le k cw⟩
  have hb : blocks (countOf k cw) ≤ blocks (tokens k) := by have := hac.out; unfold blocks; omega
  have g : Go k d t cw (blocks (countOf k cw) * 1500 + 90 + tilesMost k * (400 + 40 * tile k) + 100 + 40 + 40 + 60 + 60) 0 0 [(0, t.2.val), (1, t.2.val % 32), (2, t.1.val), (3, k.grid.1)] (thread k (countOf k cw) t.1.val t.2.val) :=
    walkA h rfl fun w x => walkB h fun s5 => walkC h fun off tot htot => walkD h htot fun m => walkT h (walkM h)
  have regs := h.initial t
  refine (g _ ⟨rfl, rfl, fun r v hr => ?_⟩).mono (by unfold steps; omega)
  rw [regs]
  have hm := mem_of_lookup hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

#print axioms follows

end Lachesis.Llama4RoutingNext
