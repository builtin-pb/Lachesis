import Kernels.Llama4Routing.Walk1

/-! # The offsets, and the call's totals -/

namespace Lachesis.Llama4Routing
open Front Flow

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {K : Nat}

def keep2 (k : KLaunch) (t : Thread k) (w x off : Nat) : Regs := (32, x) :: (44, up k x) :: (91, off) :: (93, 4 * t.2.val) :: (95, 1024 + 4 * t.2.val) :: (37, par k 1 1) :: (102, t.1.val) :: keep0 k t w

/-- What comes after the totals. -/
def tail (k : KLaunch) (t : Thread k) (x off : Nat) : Tree :=
  if t.2.val < experts k then .free 14 (TileRegion k t.1.val t.2.val x off) noWords (loop k t.1.val t.2.val (blocks k) 0) else loop k t.1.val t.2.val (blocks k) 0

theorem walkD (h : Setup k d) {w x off tot : Nat} (htot : tot < 2 ^ 32) (next : ∀ m, Go k d t K 126 m (keep2 k t w x off) (tail k t x off)) :
    Go k d t (K + 40) 101 7 ((32, x) :: (44, up k x) :: (85, tot) :: (91, off) :: (93, 4 * t.2.val) :: (95, 1024 + 4 * t.2.val) :: (37, par k 1 1) :: keep0 k t w) (rest k t.1.val t.2.val w x tot off) := by
  have ht := h.tid t
  have hc := h.cta t
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  refine Go.bar h rfl rfl ?_
  go 4
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    rw [totals, ite_eq_right (show ¬(t.1.val = 0 ∧ w % 2 ^ 32 = 3) by omega)]
    exact (next _).close (by omega) (by stay)
  rw [ind_eq] at hq
  rw [totals, ite_eq_left (show t.1.val = 0 ∧ w % 2 ^ 32 = 3 by omega)]
  go 3
  refine Go.elect h rfl ⟨.reg 106, rfl, rfl⟩ ?_
  generalize k.leader t.1 (t.2 / 32) full % 32 = l
  have hs : Arr.size.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have hz : Arr.tiles.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have ls : Arr.size.len k = 1 := rfl
  have lz : Arr.tiles.len k = 1 := rfl
  have as := h.addr_le hs
  have az := h.addr_le hz
  refine Go.aluIf (h.text t) rfl rfl rfl rfl rfl rfl (v := 1) rfl (fun hl => ?_) (fun hl => ?_)
  · have hl : l = t.2.val % 32 := by by_contra hn; simp [hn] at hl
    simp only [ite_eq_left hl]
    go 2
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq; simp at hq
    go
    refine Go.arg2 h 104 rfl rfl rfl rfl (by decide) ?_
    rw [show par k 104 4 = log k by unfold log; rfl, show par k (104 + 4) 4 = tile k by unfold tile; rfl]
    go
    go to tot * tile k % 2 ^ 32 by
      rw [a_mul, Nat.mul_comm]
    go to tot * tile k % 2 ^ 32 by
      exact h.host.sel
    refine Go.arg h 16 rfl rfl rfl rfl (by decide) ?_
    go
    refine Go.stWord h .size 0 rfl rfl rfl rfl hs (by omega) (fun _ => ofInt_add (b := Arr.size.addr k + 4 * 0) (by change (Arr.size.addr k : Int) + _ = _; omega) (by omega)) (Nat.mod_mod _ _) (.inl ⟨⟨hs, rfl⟩, rfl⟩) ?_
    refine Go.arg h 64 rfl rfl rfl rfl (by decide) ?_
    go
    refine Go.stWord h .tiles 0 rfl rfl rfl rfl hz (by omega) (fun _ => ofInt_add (b := Arr.tiles.addr k + 4 * 0) (by change (Arr.tiles.addr k : Int) + _ = _; omega) (by omega)) (Nat.mod_eq_of_lt htot) (.inr ⟨⟨hz, rfl⟩, rfl⟩) ?_
    exact ((next _).leave (by rintro f n (⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩) <;> simp)).close (by omega) (by stay)
  · have hl : ¬l = t.2.val % 32 := by intro hn; simp [hn] at hl
    simp only [ite_eq_right hl]
    go 2
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · exact (next _).close (by omega) (by stay)
    · rw [ind_eq] at hq; simp at hq

theorem walkC (h : Setup k d) {w x s5 : Nat} (next : ∀ off tot, tot < 2 ^ 32 → Go k d t K 101 7 ((32, x) :: (44, up k x) :: (85, tot) :: (91, off) :: (93, 4 * t.2.val) :: (95, 1024 + 4 * t.2.val) :: (37, par k 1 1) :: keep0 k t w) (rest k t.1.val t.2.val w x tot off)) :
    Go k d t (K + 40) 75 6 (keep1 k t w x s5) (middle k t.1.val t.2.val w x (up k x) s5) := by
  have ht := h.tid t
  have hp := h.host.experts_
  refine Go.bar h rfl rfl ?_
  refine Go.ld4 h rfl rfl rfl (h.temps t) fun a0 a1 a2 a3 => ?_
  go 6
  go to total a0 a1 a2 a3 by
    rfl
  have htot : total a0 a1 a2 a3 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  go to ind (t.2.val / 32 = 0) by
    rw [a_ltu, Nat.mod_eq_of_lt (by omega)]
    simp only [show 32 % 2 ^ 32 = (32 : Nat) by decide, show (t.2.val < 32) = (t.2.val / 32 = 0) by apply propext; omega]
  go 4
  go to offset t.2.val a0 a1 a2 (up k x) s5 by
    simp only [a_add, offset]
    rw [Nat.mod_eq_of_lt (show t.2.val / 32 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show t.2.val % 32 < 2 ^ 32 by omega)]
    rfl
  simp only [show [a0, a1, a2, a3].getD 0 0 = a0 from rfl, show [a0, a1, a2, a3].getD 1 0 = a1 from rfl, show [a0, a1, a2, a3].getD 2 0 = a2 from rfl, show [a0, a1, a2, a3].getD 3 0 = a3 from rfl]
  generalize offset t.2.val a0 a1 a2 (up k x) s5 = off
  go to ind (experts k ≤ t.2.val) by
    exact a_ges' (by omega) (by omega)
  go to 4 * t.2.val by
    exact a_shl2 (by omega)
  go
  go to 1024 + 4 * t.2.val by
    rw [a_add]; omega
  refine Go.bra (h.text t) rfl rfl rfl (fun hE => ?_) (fun hE => ?_)
  · rw [ind_ne] at hE
    rw [ite_eq_right (show ¬t.2.val < experts k by omega)]
    exact (next off _ htot).close (by omega) (by stay)
  · rw [ind_eq] at hE
    rw [ite_eq_left (show t.2.val < experts k by omega)]
    go
    refine Go.arg2 h 104 rfl rfl rfl rfl (by decide) ?_
    rw [show par k 104 4 = log k by unfold log; rfl, show par k (104 + 4) 4 = tile k by unfold tile; rfl]
    go
    go to off * tile k % 2 ^ 32 by
      rw [a_mul, Nat.mul_comm]
    go to off * tile k % 2 ^ 32 by
      exact h.host.sel
    refine Go.st h rfl rfl rfl rfl (h.shAt t (v := offsetVar) (by simp) (i := t.2.val) (by change _ < 512; omega) (ofInt_add (b := 1024 + 4 * t.2.val) (by omega) (by omega))) (Nat.mod_mod _ _) ?_
    exact (next off _ htot).close (by omega) (by stay)

end Lachesis.Llama4Routing
