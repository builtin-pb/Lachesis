import Kernels.Llama4Routing.Walk9

/-! # The thread follows its tree -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The flag's test, the last barrier and the exit. -/
theorem walkEnd (h : Setup k d) {it m : Nat} {b : Regs} (hf : b.lookup 5 = some 262144) : Go k d t 20 2017 m b (last k it) := by
  have h1 : flag k < 256 := by rw [← flag_eq]; exact par_lt k 0 1
  refine Go.arg h 0 rfl rfl (by simp [opd, hf]; rfl) rfl (by decide) ?_
  rw [flag_eq]
  go
  unfold last
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    refine Go.yes (by omega) ?_
    exact Go.exit h rfl rfl
  · rw [ind_eq] at hq
    refine Go.no (by omega) ?_
    refine Go.bar h rfl rfl ?_
    refine Go.fence h rfl rfl ?_
    exact Go.exit h rfl rfl

theorem walkLoop (h : Setup k d) : ∀ n it : Nat, n + it = blocks k → t.1.val + it * k.grid.1 < blocks k → ∀ m, Go k d t (n * 1500 + 40) 475 m (keepB k t (t.1.val + it * k.grid.1)) (loop k t.1.val t.2.val n it) := by
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hE := h.host.experts_
  have hB := h.host.blocks_le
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
    have hu : loop k t.1.val t.2.val (n + 1) it = iter k t.1.val t.2.val it (t.1.val + it * k.grid.1) (loop k t.1.val t.2.val n (it + 1)) := by rw [loop, ite_eq_left hb]
    rw [hu]
    have hl : ¬t.1.val + it * k.grid.1 + k.grid.1 < blocks k → loop k t.1.val t.2.val n (it + 1) = last k (it + 1) := by
      intro hq
      cases n with
      | zero => rfl
      | succ n => rw [loop, ite_eq_right (by rw [hs]; exact hq)]
    clear hu hs hn
    revert ih hl
    generalize loop k t.1.val t.2.val n (it + 1) = R
    generalize t.1.val + it * k.grid.1 = b at hb ⊢
    intro ih hl
    obtain ⟨N, hN'⟩ : ∃ N, N = n * 1500 + 40 := ⟨_, rfl⟩
    have back (m : Nat) (n : Nat) (x : Eight) : Go k d t (N + 30) 2011 m (keepX k t b n x) R := by
      go to b + k.grid.1 by
        rw [a_add]; omega
      go to 1024 * k.grid.1 by
        change (k.grid.1 <<< 10) % 2 ^ 32 = _
        rw [Nat.shiftLeft_eq]; omega
      go to 1024 * (b + k.grid.1) + 512 by
        rw [a_add]; omega
      go to 1024 * (b + k.grid.1) + t.2.val + 896 by
        rw [a_add]; omega
      go
      refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
        exact (ih hq m).close (by omega) (by stay)
      · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
        rw [hl hq]
        exact (walkEnd h rfl).mono (by omega)
    have bd (m : Nat) : Go k d t (N + 1300) 478 m (keepB k t b) (body k t.1.val t.2.val it b R) := by
      have mid (m : Nat) : Go k d t (N + 1290) 482 m (keepB k t b) (.act (base it + 2) (.bar PC.countsCleared) fun _ => ticks k t.1.val t.2.val it b fun x => .act (base it + 19) (.bar PC.countsReady) fun _ => tally k t.1.val t.2.val it <| .act (base it + 24) (.bar PC.placesReady) fun _ => looks k t.1.val t.2.val it b x R) := by
        refine Go.bar h rfl rfl ?_
        go
        refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
        · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
          exact (ticks8 h (by unfold tok; omega) fun n hn8 hn x hx => walkL h hb hn8 hn hx (back _ n x)).close (by omega) (by stay)
        · exact (ticksLast h (by omega) fun n hn8 hn x hx => walkL h hb hn8 hn hx (back _ n x)).close (by omega) (by stay)
      go to ind (experts k ≤ t.2.val) by
        exact a_ges' (by omega) (by omega)
      unfold body clear
      refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne] at hq
        refine Go.no (by omega) ?_
        exact (mid m).close (by omega) (by stay)
      · rw [ind_eq] at hq
        refine Go.yes (by omega) ?_
        go
        refine Go.st h rfl rfl rfl rfl (h.shAt t (v := countVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (ofInt_add (b := 1536 + 4 * t.2.val) (by omega) (by omega))) rfl ?_
        exact (mid m).close (by omega) (by stay)
    refine Go.mono (n := N + 1300 + 10) ?_ (by omega)
    go
    unfold iter
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      refine Go.yes (by omega) ?_
      exact (bd m).close (by omega) (by stay)
    · rw [ind_eq] at hq
      refine Go.no (by omega) ?_
      refine Go.bar h rfl rfl ?_
      exact (bd _).close (by omega) (by stay)

theorem walkM (h : Setup k d) {m : Nat} : Go k d t (blocks k * 1500 + 90) 443 m (keep3 k t) (loop k t.1.val t.2.val (blocks k) 0) := by
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hE := h.host.experts_
  have hB := h.host.blocks_le
  have hc := h.cta t
  have hG := h.host.grid1
  have hL := h.host.locals_
  have cx : Arr.counts.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lx : Arr.counts.len k = 2 * experts k := rfl
  have ax := h.addr_le cx
  refine Go.mono (n := blocks k * 1500 + 40 + 45) ?_ (by omega)
  obtain ⟨N, hN'⟩ : ∃ N, N = blocks k * 1500 + 40 := ⟨_, rfl⟩
  rw [← hN']
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq; omega
  go
  go to 1536 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.arg h 120 rfl rfl rfl rfl (by decide) ?_
  refine Go.arg2 h 112 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.stride, show par k 112 4 = start k by unfold start; rfl]
  go to locals k by
    change (par k 120 4 <<< 0) % 2 ^ 32 = _
    rw [Nat.shiftLeft_zero, show par k 120 4 = locals k by unfold locals; rfl]; omega
  go to blocks k - 1 by
    rw [a_add]; omega
  refine Go.arg h 80 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.ids]
  refine Go.arg h 168 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 112 rfl rfl rfl rfl (by decide) ?_
  refine Go.arg h 116 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.stride, show par k 112 4 = start k by unfold start; rfl]
  go
  refine Go.alu (w := 4294967295) (h.text t) rfl rfl rfl rfl rfl (by rfl) ?_
  refine Go.alu (w := 0) (h.text t) rfl rfl rfl rfl rfl (by rfl) ?_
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
  go to 1024 * t.1.val + 512 by
    change (1024 * t.1.val ||| 512) % 2 ^ 32 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 10) (b := 512) (by omega) t.1.val
    rw [show 1024 * t.1.val = 2 ^ 10 * t.1.val by rfl, ← this]; omega
  go to 1024 * t.1.val + t.2.val by
    change (t.2.val ||| 1024 * t.1.val) % 2 ^ 32 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 10) (b := t.2.val) (by omega) t.1.val
    rw [Nat.or_comm, show 1024 * t.1.val = 2 ^ 10 * t.1.val by rfl, ← this]; omega
  go to 1024 * t.1.val + t.2.val + 896 by
    rw [a_add]; omega
  have := walkLoop (t := t) h (blocks k) 0 (Nat.add_zero _) (by omega) m
  simp only [Nat.zero_mul, Nat.add_zero] at this
  exact this.close (by omega) (by stay)

/-- The steps of a thread, at most. -/
def steps (k : KLaunch) : Nat := blocks k * 1500 + tilesMost k * (400 + 40 * tile k) + 1000

/-- **The thread follows its tree**, whatever its loads return. -/
theorem follows (h : Setup k d) (t : Thread k) : Flow.Sim (env k d t) (Ok k d t) (treePlan (env k d t)) (steps k) (env k d t).start (thread k t.1.val t.2.val) := by
  have g : Go k d t (blocks k * 1500 + 90 + tilesMost k * (400 + 40 * tile k) + 100 + 40 + 40 + 60 + 40) 0 0 [(0, t.2.val), (1, t.2.val % 32), (2, t.1.val), (3, k.grid.1)] (thread k t.1.val t.2.val) :=
    walkA h fun w x => walkB h fun s5 => walkC h fun off tot htot => walkD h htot fun m => walkT h (walkM h)
  have regs := h.initial t
  refine (g _ ⟨rfl, rfl, fun r v hr => ?_, trivial⟩).mono (by unfold steps; omega)
  rw [regs]
  have hm := mem_of_lookup hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

#print axioms follows

end Lachesis.Llama4Routing
