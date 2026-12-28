import Kernels.Llama4RoutingNext.Arith

/-! # The lines, one after another: the counts and their sums -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)] {K : Nat}

/-- One computation, its value as the machine has it, or `to` a better name `by` a proof. -/
syntax "go" (num)? : tactic
syntax "go" "to" term "by" tacticSeq : tactic
macro_rules
  | `(tactic| go) => `(tactic| refine Go.aluTo ‹Setup _ _› rfl rfl rfl rfl rfl (by first | (simp only [a_mov, a_add, a_add64, a_mul, a_mad, a_sub, a_shr, a_sel_ind, a_eq, a_ne, a_eq16, a_eq64, a_ne64, a_ltu, a_gtu, a_geu, a_lts, a_gts, a_ges, ind_or, ind_and, ind_not]; exact rfl) | exact rfl) ?_)
  | `(tactic| go $n) => `(tactic| iterate $n go)
  | `(tactic| go to $w by $s) => `(tactic| refine Go.aluTo (w := $w) ‹Setup _ _› rfl rfl rfl rfl rfl (by $s) ?_)

/-- The registers named are found. -/
macro "stay" : tactic => `(tactic| (repeat first | exact trivial | refine ⟨rfl, ?_⟩))

/-- Where several ways meet, the rest is proved once. -/
theorem Go.join {n n' pc q m : Nat} {b b' : Regs} {T : Tree} (h : Go k d t cw n q m b' T → Go k d t cw n' pc m b T) (h' : Go k d t cw n q m b' T) : Go k d t cw n' pc m b T := h h'

/-- The registers that stay. -/
def keep0 (k : KLaunch) (ac : Nat) (t : Thread k) (w : Nat) : Regs :=
  [(2, t.1.val), (3, k.grid.1), (4, 262144), (5, t.2.val), (6, t.2.val / 32), (7, w), (9, par k 0 1), (17, 1), (18, ac), (20, blocks ac), (21, par k 1 1), (24, experts k), (28, tile k), (29, tile k), (36, tilesMost k), (34, log k)]

/-- What the kernel makes of the count: none below zero, and no more than the rows. -/
theorem clamp (k : KLaunch) (hN : tokens k < 2 ^ 31) (h0 : Arr.live.addr k ≠ 0) (w : Nat) : AluOp.apply (.max 32 true) [AluOp.apply (.min 32 true) [tokens k, w], 0] = countOf k w := by
  have h1 : AluOp.apply (.min 32 true) [tokens k, w] = if toInt 32 w < toInt 32 (tokens k) then w % 2 ^ 32 else tokens k % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  have h2 (q : Nat) : AluOp.apply (.max 32 true) [q, 0] = if toInt 32 q < toInt 32 0 then 0 % 2 ^ 32 else q % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  rw [h1, h2, countOf, ite_eq_right h0]
  unfold toInt
  split_ifs <;> omega

theorem walkA (h : Setup k d) (hc : ac = countOf k cw) (next : ∀ w x, Go k d t cw K 46 1 ((38, x) :: (1, t.2.val % 32) :: keep0 k ac t w) (sums k ac t.1.val t.2.val w x)) :
    Go k d t cw (K + 60) 0 0 [(0, t.2.val), (1, t.2.val % 32), (2, t.1.val), (3, k.grid.1)] (thread k ac t.1.val t.2.val) := by
  have ht := h.tid t
  have hR := h.host.tokens_lt
  have hN := h.host.count_lt (ac := ac)
  have hac := hac.out
  have hE := h.host.experts_
  have hT := h.host.tile_lt
  have hB := h.host.blocks_le ac
  go 2
  go to t.2.val / 32 by
    rw [a_shr, Nat.mod_eq_of_lt (by omega)]; exact Nat.shiftRight_eq_div_pow _ 5
  refine Go.shfl h (v := t.2.val / 32) (src := 0) (j := 0) (ok := true) rfl rfl rfl rfl rfl rfl (src_idx (by omega)) rfl (by omega) fun w => ?_
  have mid : Go k d t cw (K + 34) 17 1 ((14, ac) :: (13, tokens k) :: (9, par k 0 1) :: (7, w) :: (6, t.2.val / 32) :: (5, t.2.val) :: (4, 262144) :: (1, t.2.val % 32) :: (2, t.1.val) :: (3, k.grid.1) :: [])
      (if t.2.val < experts k then .act 1 (.ld 4 [word k .counts t.2.val]) fun x => sums k ac t.1.val t.2.val w (x.headD 0) else sums k ac t.1.val t.2.val w 0) := by
    refine Go.arg h 192 rfl rfl rfl rfl (by decide) ?_
    rw [h.host.each]
    go to ac by
      rw [a_mul, Nat.one_mul]; omega
    go to ac + 1023 by
      rw [a_add]; omega
    go to blocks ac by
      rw [a_shr, Nat.mod_eq_of_lt (by omega)]; unfold blocks; exact Nat.shiftRight_eq_div_pow _ 10
    refine Go.arg h 1 rfl rfl rfl rfl (by decide) ?_
    go
    refine Go.arg h 112 rfl rfl rfl rfl (by decide) ?_
    refine Go.experts2 h rfl rfl rfl ?_
    go 2
    refine Go.arg h 120 rfl rfl rfl rfl (by decide) ?_
    rw [show par k 120 4 = tile k by unfold tile; rfl]
    go to tile k by
      rw [a_sel_ind]; split
      · rfl
      · rename_i hn; rw [h.host.shl fun e => hn (h.host.flag_iff.2 e)]; omega
    go to tokens k by
      rw [a_mul, Nat.one_mul]; omega
    go to min (experts k) (tokens k) by
      change (if Cmp.lt.on 32 false (tokens k) (experts k) then tokens k % 2 ^ 32 else experts k % 2 ^ 32) = _
      simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Int.ofNat_lt]
      split <;> omega
    go to tokens k - min (experts k) (tokens k) by
      rw [a_sub]; unfold ofInt; omega
    refine Go.experts2 h rfl rfl rfl ?_
    have hT0 := h.host.tile_pos
    refine Go.join (n := K + 14) (q := 37) (b' := (35, (tokens k - min (experts k) (tokens k)) / tile k) :: (31, min (experts k) (tokens k)) :: [(34, log k), (1, t.2.val % 32), (2, t.1.val), (3, k.grid.1), (4, 262144), (5, t.2.val), (6, t.2.val / 32), (7, w), (9, par k 0 1), (17, 1), (18, ac), (20, blocks ac), (21, par k 1 1), (24, experts k), (28, tile k), (29, tile k)]) (fun cont => ?_) ?_
    · refine Go.bra (q := 36) h rfl rfl rfl (fun _ => ?_) (fun hq => ?_)
      · refine Go.aluTo (w := (tokens k - min (experts k) (tokens k)) / tile k) h rfl rfl rfl rfl (div_ok ?_) (Flow.a_div_nat (by omega) (by omega)) ?_
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact cont.close (by omega) (by stay)
      · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hq (h.host.flag_iff.2 e)
        go to (tokens k - min (experts k) (tokens k)) / tile k by
          exact h.host.shr hf (by omega)
        refine Go.jump h rfl rfl ?_
        exact cont.close (by omega) (by stay)
    go to tilesMost k by
      have := h.host.tilesMost_le; have := h.host.places_lt
      rw [a_add, Nat.add_comm, most_eq]; omega
    go to ind (experts k ≤ t.2.val) by
      exact a_ges' (by omega) (by omega)
    go
    refine Go.bra (q := 46) h rfl rfl rfl (fun hE => ?_) (fun hE => ?_)
    · rw [ind_ne] at hE
      rw [ite_eq_right (show ¬t.2.val < experts k by omega)]
      exact (next w 0).close (by omega) (by stay)
    · rw [ind_eq] at hE
      rw [ite_eq_left (show t.2.val < experts k by omega)]
      refine Go.arg h 8 rfl rfl rfl rfl (by decide) ?_
      go
      go to 4 * t.2.val by
        exact a_wide (by omega)
      have hx : Arr.counts.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
      have hl : Arr.counts.len k = 2 * experts k := rfl
      have := h.addr_le hx
      go to Arr.counts.addr k + 4 * t.2.val by
        change (Arr.counts.addr k + 4 * t.2.val) % 2 ^ 64 = _; omega
      refine Go.ld h rfl rfl rfl (h.wordAt t (x := .counts) hx (i := t.2.val) (by omega) fun _ => disp64 (by omega) (by omega)) fun x => ?_
      exact (next w x).close (by omega) (by stay)
  refine Go.arg h 0 rfl rfl rfl rfl (by decide) ?_
  go
  have start : Go k d t cw (K + 48) 7 1 ((9, par k 0 1) :: (7, w) :: (6, t.2.val / 32) :: (5, t.2.val) :: (4, 262144) :: (1, t.2.val % 32) :: (2, t.1.val) :: (3, k.grid.1) :: [])
      (if t.2.val < experts k then .act 1 (.ld 4 [word k .counts t.2.val]) fun x => sums k ac t.1.val t.2.val w (x.headD 0) else sums k ac t.1.val t.2.val w 0) := by
    refine Go.arg h 104 rfl rfl rfl rfl (by decide) ?_
    have hl : par k 104 8 < 2 ^ 64 := par_lt k 104 8
    go
    refine Go.bra (q := 13) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have h0 : Arr.live.addr k ≠ 0 := by
        rw [ind_ne] at hq; intro e; exact hq (by rw [show par k 104 8 = 0 from e])
      refine Go.arg h 96 rfl rfl rfl rfl (by decide) ?_
      rw [show par k 96 4 = tokens k by unfold tokens; rfl]
      refine Go.count h rfl rfl rfl h0 (h.wordAt t (x := .live) h0 (i := 0) Nat.one_pos fun hl => disp64 (b := Arr.live.addr k + 4 * 0) (by change (par k 104 8 : Int) + _ = (par k 104 8 + 4 * 0 : Nat); omega) hl) fun v => ?_
      refine Go.counted h rfl rfl rfl rfl fun hv => ?_
      subst hv
      go to ac by
        rw [hc]; exact clamp k hR h0 v
      exact mid.close (by omega) (by stay)
    · have h0 : Arr.live.addr k = 0 := by
        rw [ind_eq, not_not, Nat.mod_eq_of_lt hl] at hq; exact hq
      refine Go.arg h 96 rfl rfl rfl rfl (by decide) ?_
      rw [show par k 96 4 = tokens k by unfold tokens; rfl]
      go to ac by
        rw [hc, countOf, ite_eq_left h0]; rfl
      refine Go.jump h rfl rfl ?_
      exact mid.close (by omega) (by stay)
  refine Go.bra (q := 7) h rfl rfl rfl (fun _ => ?_) (fun _ => ?_)
  · exact start.close (by omega) (by stay)
  · exact start.close (by omega) (by stay)

end Lachesis.Llama4RoutingNext
