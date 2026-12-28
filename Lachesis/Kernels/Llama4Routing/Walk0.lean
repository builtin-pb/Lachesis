import Kernels.Llama4Routing.Arith

/-! # The lines, one after another: the counts and their sums -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {K : Nat}

/-- One computation, its value as the machine has it, or `to` a better name `by` a proof. -/
syntax "go" (num)? : tactic
syntax "go" "to" term "by" tacticSeq : tactic
macro_rules
  | `(tactic| go) => `(tactic| refine Go.alu (Setup.text ‹Setup _ _› _) rfl rfl rfl rfl rfl (by first | (simp only [a_mov, a_add, a_mul, a_mad, a_sub, a_shr, a_sel_ind, a_eqs, a_nes, a_ltu, a_gtu, a_geu, a_lts, a_gts, a_ges, ind_or, ind_and, ind_not]; exact rfl) | exact rfl) ?_)
  | `(tactic| go $n) => `(tactic| iterate $n go)
  | `(tactic| go to $w by $s) => `(tactic| refine Go.alu (w := $w) (Setup.text ‹Setup _ _› _) rfl rfl rfl rfl rfl (by $s) ?_)

/-- The registers named are found. -/
macro "stay" : tactic => `(tactic| (repeat first | exact trivial | refine ⟨rfl, ?_⟩))

/-- Where several ways meet, the rest is proved once. -/
theorem Go.join {n n' pc q m : Nat} {b b' : Regs} {T : Tree} (h : Go k d t n q m b' T → Go k d t n' pc m b T) (h' : Go k d t n q m b' T) : Go k d t n' pc m b T := h h'

/-- The registers that stay. -/
def keep0 (k : KLaunch) (t : Thread k) (w : Nat) : Regs :=
  [(2, t.1.val), (3, k.grid.1), (5, 262144), (6, t.2.val), (7, t.2.val / 32), (8, w),
    (13, tokens k), (15, blocks k), (22, tile k), (27, tilesMost k), (30, experts k)]

theorem walkA (h : Setup k d) (next : ∀ w x, Go k d t K 36 1 ((32, x) :: (1, t.2.val % 32) :: keep0 k t w) (sums k t.1.val t.2.val w x)) :
    Go k d t (K + 40) 0 0 [(0, t.2.val), (1, t.2.val % 32), (2, t.1.val), (3, k.grid.1)] (thread k t.1.val t.2.val) := by
  have ht := h.tid t
  have hN := h.host.tokens_lt
  have hE := h.host.experts_
  have hT := h.host.tile_lt
  have hB := h.host.blocks_le
  go 3
  go to t.2.val / 32 by
    rw [a_shr, Nat.mod_eq_of_lt (by omega)]; exact Nat.shiftRight_eq_div_pow _ 5
  refine Go.shfl h (v := t.2.val / 32) (src := 0) (j := 0) (ok := true) rfl rfl rfl rfl rfl rfl (src_idx (by omega)) rfl (by omega) fun w => ?_
  refine Go.arg2 h 96 rfl rfl rfl rfl (by decide) ?_
  rw [show par k 96 4 = tokens k by unfold tokens; rfl, show par k (96 + 4) 4 = experts k by unfold experts; rfl]
  refine Go.arg h 176 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.each]
  go to tokens k by
    rw [a_mul, Nat.one_mul]; omega
  go to tokens k + 1023 by
    rw [a_add]; omega
  go to blocks k by
    rw [a_shr, Nat.mod_eq_of_lt (by omega)]; unfold blocks; exact Nat.shiftRight_eq_div_pow _ 10
  refine Go.arg h 1 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg2 h 104 rfl rfl rfl rfl (by decide) ?_
  rw [show par k 104 4 = log k by unfold log; rfl, show par k (104 + 4) 4 = tile k by unfold tile; rfl]
  go 2
  go to tile k by
    rw [a_sel_ind]; split
    · rfl
    · rename_i hn; rw [h.host.shl fun e => hn (h.host.flag_iff.2 e)]; omega
  go to min (experts k) (tokens k) by
    change (if Cmp.lt.on 32 false (tokens k) (experts k) then tokens k % 2 ^ 32 else experts k % 2 ^ 32) = _
    simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Int.ofNat_lt]
    split <;> omega
  go to tokens k - min (experts k) (tokens k) by
    rw [a_sub]; unfold ofInt; omega
  have hT0 := h.host.tile_pos
  refine Go.join (n := K + 15) (q := 23) (b' := [(26, (tokens k - min (experts k) (tokens k)) / tile k), (23, min (experts k) (tokens k)), (22, tile k), (1, t.2.val % 32), (2, t.1.val), (3, k.grid.1), (5, 262144), (6, t.2.val), (7, t.2.val / 32), (8, w), (13, tokens k), (15, blocks k)]) (fun cont => ?_) ?_
  · refine Go.bra (h.text t) rfl rfl rfl (fun _ => ?_) (fun hq => ?_)
    · refine Go.alu (w := (tokens k - min (experts k) (tokens k)) / tile k) (h.text t) rfl rfl rfl rfl (div_ok ?_) (a_div_nat (by omega) (by omega)) ?_
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact cont.close (by omega) (by stay)
    · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hq (h.host.flag_iff.2 e)
      refine Go.arg h 104 rfl rfl rfl rfl (by decide) ?_
      rw [show par k 104 4 = log k by unfold log; rfl]
      go to (tokens k - min (experts k) (tokens k)) / tile k by
        exact h.host.shr hf (by omega)
      refine Go.jump (h.text t) rfl rfl ?_
      exact cont.close (by omega) (by stay)
  go to tilesMost k by
    have := h.host.tilesMost_le; have := h.host.places_lt
    rw [a_add, Nat.add_comm, most_eq]; omega
  refine Go.arg h 0 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun _ => ?_) (fun _ => ?_)
  all_goals
    refine Go.arg h 100 rfl rfl rfl rfl (by decide) ?_
    rw [show par k 100 4 = experts k by unfold experts; rfl]
    go to ind (experts k ≤ t.2.val) by
      exact a_ges' (by omega) (by omega)
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hE => ?_) (fun hE => ?_)
    · rw [ind_ne] at hE
      rw [ite_eq_right (show ¬t.2.val < experts k by omega)]
      exact (next w 0).close (by omega) (by stay)
    · rw [ind_eq] at hE
      rw [ite_eq_left (show t.2.val < experts k by omega)]
      refine Go.arg h 8 rfl rfl rfl rfl (by decide) ?_
      go
      go to 4 * t.2.val by
        exact a_wide4 (by omega)
      have hx : Arr.counts.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
      have hl : Arr.counts.len k = 2 * experts k := rfl
      have := h.addr_le hx
      go to Arr.counts.addr k + 4 * t.2.val by
        change (Arr.counts.addr k + 4 * t.2.val) % 2 ^ 64 = _; omega
      refine Go.ld h rfl rfl rfl (h.wordAt t (x := .counts) hx (i := t.2.val) (by omega) fun _ => ofInt_add (by omega) (by omega)) fun x => ?_
      exact (next w x).close (by omega) (by stay)

end Lachesis.Llama4Routing
