import Kernels.Llama4RoutingNext.Walk1

/-! # The offsets, and the call's totals -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)] {K : Nat}

def keep2 (k : KLaunch) (ac : Nat) (t : Thread k) (w x off : Nat) : Regs := (38, x) :: (48, up k x) :: (95, off) :: (96, 4 * t.2.val) :: (103, t.1.val) :: keep0 k ac t w

/-- What comes after the totals. -/
def tail (k : KLaunch) (ac : Nat) (t : Thread k) (x off : Nat) : Tree :=
  if t.2.val < experts k then .free 14 (TileRegion k t.1.val t.2.val x off) noWords (loop k ac t.1.val t.2.val (blocks ac) 0) else loop k ac t.1.val t.2.val (blocks ac) 0

theorem walkD (h : Setup k d) {w x off tot : Nat} (htot : tot < 2 ^ 32) (next : ∀ m, Go k d t cw K 135 m (keep2 k ac t w x off) (tail k ac t x off)) :
    Go k d t cw (K + 40) 111 7 ((38, x) :: (48, up k x) :: (89, tot) :: (95, off) :: (96, 4 * t.2.val) :: keep0 k ac t w) (rest k ac t.1.val t.2.val w x tot off) := by
  have ht := h.tid t
  have hc := h.cta t
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  refine Go.bar h rfl rfl ?_
  go 4
  refine Go.bra (q := 135) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    rw [totals, ite_eq_right (show ¬(t.1.val = 0 ∧ w % 2 ^ 32 = 3) by omega)]
    exact (next _).close (by omega) (by stay)
  rw [ind_eq] at hq
  rw [totals, ite_eq_left (show t.1.val = 0 ∧ w % 2 ^ 32 = 3 by omega)]
  go 3
  refine Go.elect h rfl ⟨.reg 107, rfl, rfl⟩ ?_
  generalize k.leader t.1 (t.2 / 32) full % 32 = l
  have hs : Arr.size.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have hz : Arr.tiles.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have ls : Arr.size.len k = 1 := rfl
  have lz : Arr.tiles.len k = 1 := rfl
  have as := h.addr_le hs
  have az := h.addr_le hz
  refine Go.aluIf h rfl rfl rfl rfl rfl rfl (fun hl v hv => ?_) (fun hl => ?_)
  · have hl : l = t.2.val % 32 := by by_contra hn; simp [hn] at hl
    obtain rfl : v = 1 := hv
    simp only [ite_eq_left hl]
    go 2
    refine Go.bra (q := 135) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; simp at hq
    go
    go
    go to tot * tile k % 2 ^ 32 by
      rw [a_mul, Nat.mul_comm]
    go to tot * tile k % 2 ^ 32 by
      exact h.host.sel
    refine Go.arg h 16 rfl rfl rfl rfl (by decide) ?_
    go
    refine Go.stWord h .size 0 rfl rfl rfl rfl hs (by omega) (fun _ => disp64 (b := Arr.size.addr k + 4 * 0) (by change (Arr.size.addr k : Int) + _ = _; omega) (by omega)) (Nat.mod_mod _ _) (.inl ⟨⟨hs, rfl⟩, rfl⟩) ?_
    refine Go.arg h 64 rfl rfl rfl rfl (by decide) ?_
    go
    refine Go.stWord h .tiles 0 rfl rfl rfl rfl hz (by omega) (fun _ => disp64 (b := Arr.tiles.addr k + 4 * 0) (by change (Arr.tiles.addr k : Int) + _ = _; omega) (by omega)) (Nat.mod_eq_of_lt htot) (.inr ⟨⟨hz, rfl⟩, rfl⟩) ?_
    exact ((next _).leave (by rintro f n (⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩) <;> simp)).close (by omega) (by stay)
  · have hl : ¬l = t.2.val % 32 := by intro hn; simp [hn] at hl
    simp only [ite_eq_right hl]
    go 2
    refine Go.bra (q := 135) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · exact (next _).close (by omega) (by stay)
    · rw [ind_eq] at hq; simp at hq

theorem walkC (h : Setup k d) {w x s5 : Nat} (next : ∀ off tot, tot < 2 ^ 32 → Go k d t cw K 111 7 ((38, x) :: (48, up k x) :: (89, tot) :: (95, off) :: (96, 4 * t.2.val) :: keep0 k ac t w) (rest k ac t.1.val t.2.val w x tot off)) :
    Go k d t cw (K + 40) 86 6 (keep1 k ac t w x s5) (middle k ac t.1.val t.2.val w x (up k x) s5) := by
  have ht := h.tid t
  have hp := h.host.experts_
  go to ind (experts k ≤ t.2.val) by
    exact a_ges' (by omega) (by omega)
  refine Go.bar h rfl rfl ?_
  refine Go.ld4 h rfl rfl rfl (h.temps t) fun a0 a1 a2 a3 => ?_
  go 6
  go to total a0 a1 a2 a3 by
    rfl
  have htot : total a0 a1 a2 a3 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  go 5
  go to offset t.2.val a0 a1 a2 (up k x) s5 by
    simp only [a_add, offset]
    rw [Nat.mod_eq_of_lt (show t.2.val / 32 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show t.2.val % 32 < 2 ^ 32 by omega)]
    rfl
  simp only [show [a0, a1, a2, a3].getD 0 0 = a0 from rfl, show [a0, a1, a2, a3].getD 1 0 = a1 from rfl, show [a0, a1, a2, a3].getD 2 0 = a2 from rfl, show [a0, a1, a2, a3].getD 3 0 = a3 from rfl]
  generalize offset t.2.val a0 a1 a2 (up k x) s5 = off
  go to 4 * t.2.val by
    exact a_shl2 (by omega)
  go
  go to 1024 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.bra (q := 111) h rfl rfl rfl (fun hE => ?_) (fun hE => ?_)
  · rw [ind_ne] at hE
    rw [ite_eq_right (show ¬t.2.val < experts k by omega)]
    exact (next off _ htot).close (by omega) (by stay)
  · rw [ind_eq] at hE
    rw [ite_eq_left (show t.2.val < experts k by omega)]
    go
    go
    go to off * tile k % 2 ^ 32 by
      rw [a_mul, Nat.mul_comm]
    go to off * tile k % 2 ^ 32 by
      exact h.host.sel
    refine Go.st h rfl rfl rfl rfl (h.shAt t (v := offsetVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (disp32 (b := 1024 + 4 * t.2.val) (by omega) (by omega))) (Nat.mod_mod _ _) ?_
    exact (next off _ htot).close (by omega) (by stay)

end Lachesis.Llama4RoutingNext
