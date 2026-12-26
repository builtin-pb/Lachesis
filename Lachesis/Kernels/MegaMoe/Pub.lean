import Kernels.MegaMoe.SchedR

/-! # A task is told whole

The scheduler stores a task's eight words in two halves, from one standing; so what a lane reads of a round's task at several lines are numbers that the scheduler had together. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The words of a task: its kind, expert, first block of the expert's counted from it, slice; its block, rows, and two numbers of the second layer's. -/
def taskV : List Term := [.var 138404, .var 138407, .var 138408, .var 138400, .var 138401, .var 138409, .var 138403, .var 138402]

theorem slotO : onceOk 1270 [2689, 2711] [(1264, 1271), (2690, 2700), (2712, 2731), (5923, 5924)] = true := onceS0

namespace World
/-- A task's word, from where the scheduler stood before its first half. -/
def Told8 (W : World k d C) (c n x y : Nat) (u : Thread k) (iu : Nat) : Prop := iu < (W.runs u).length ∧ W.Past u iu ∧ ld u.1 + ln u = c ∧ u.1.val = ld c ∧ wp u = 7 ∧ cnt (W.st u) 1270 iu = n + 1 ∧
  ((W.pc u iu = 2689 ∧ ∃ tm, taskV[x]? = some tm ∧ y = tm.eval (W.ρ u iu) % 2 ^ 32) ∨ W.pc u iu = 2711 ∧ y = 0)

theorem task_word {c n x y : Nat} {w : W.E} (hw : W.SlotW c n x w) (hy : W.H.wv w = .num y) (hx : x < 8) : ∃ u iu, Told8 W c n x y u iu := by
  obtain ⟨u, iu, i0, y', k1, k2, a1, -, a2, a3, a4, k3, k4, -, k5, a', xs, mb', b, k6, k7, v, k8, k9⟩ := hw
  obtain rfl : y = y' := by
    have : W.H.wv w = .num y' := by simp [Exec.wv, k5, Exec.acc?]
    rw [hy] at this; exact Val.num.inj this
  have hT : ∃ T, (W.pc u iu, T) ∈ taskT := by
    have k3 := k3
    simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at k3
    rcases k3 with ((h | h) | h) | h <;> rw [h] <;> simp [taskT]
  obtain ⟨T, hT⟩ := hT
  have hc := List.all_eq_true.1 taskT_ok _ hT
  simp only at hc
  rw [k6] at hc
  have hc : xs.map (rd (bankAt (W.pc u iu))) = T.map some := of_decide_eq_true hc
  have e1 : (T.map some)[x % 4]? = some (rd (bankAt (W.pc u iu)) b) := by rw [← hc, List.getElem?_map, k7]; rfl
  rw [List.getElem?_map] at e1
  obtain ⟨tm, e2, e3⟩ := Option.map_eq_some_iff.1 e1
  have N := W.nx (List.getElem?_eq_getElem k2)
  have e4 := rd_ok N.win N.lt32 N.on.2 e3.symm
  rw [k8] at e4
  have e5 : y = tm.eval (W.ρ u iu) % 2 ^ 32 := by rw [k9, Option.some.inj e4]
  have T' := W.way u
  -- the second half stands two lines behind the first
  have back : ∀ p, W.pc u iu = p + 2 → p + 2 < len → headOf (p + 2) ≤ p → 1270 ∉ [p, p + 1] → iu - 2 < (W.runs u).length ∧ W.Past u (iu - 2) ∧ W.pc u (iu - 2) = p ∧ cnt (W.st u) 1270 (iu - 2) = n + 1 ∧ ∀ v, 100000 ≤ v → W.ρ u iu v = W.ρ u (iu - 2) v := fun p h1 h2 h3 h4 => by
    obtain ⟨m1, m2, m3, m4⟩ := T'.at_ (q := p) k2.le h1 h2 h3 (by omega)
    rw [show p + 2 - p = 2 by omega] at m1 m2 m3 m4
    refine ⟨m3, k1.mono (by omega), m2, ?_, fun v hv => ?_⟩
    · rw [← a4]; refine (cnt_same (by omega) fun m h5 h6 => ?_).symm
      have : m = iu - 2 ∨ m = iu - 2 + 1 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
      rcases this with rfl | rfl
      · rw [m2]; exact Ne.symm h4.1
      · rw [m4]; exact Ne.symm h4.2
    · have := T'.still' (q := p) k2.le h1 h2 h3 (by omega) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at h2; omega)
      rw [show p + 2 - p = 2 by omega] at this; exact this
  have hx' : x = x % 4 + 4 * half (W.pc u iu) := by omega
  simp only [taskT, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · refine ⟨u, iu, k2, k1, a1, a2, a3, a4, .inl ⟨h, tm, ?_, e5⟩⟩
    rw [h] at hx'
    have : x < 4 := by have : half 2689 = 0 := rfl; omega
    rw [Nat.mod_eq_of_lt this] at e2
    rw [show taskV = [.var 138404, .var 138407, .var 138408, .var 138400] ++ [.var 138401, .var 138409, .var 138403, .var 138402] from rfl, List.getElem?_append_left this]; exact e2
  · obtain ⟨b1, b2, b3, b4, b5⟩ := back 2689 h (by decide) (by decide +kernel) (by decide)
    refine ⟨u, iu - 2, b1, b2, a1, a2, a3, b4, .inl ⟨b3, tm, ?_, ?_⟩⟩
    · rw [h] at hx'
      have h4 : half 2691 = 1 := rfl
      rw [show taskV = [.var 138404, .var 138407, .var 138408, .var 138400] ++ [.var 138401, .var 138409, .var 138403, .var 138402] from rfl, List.getElem?_append_right (by change 4 ≤ x; omega)]
      change _[x - 4]? = _
      rw [show x - 4 = x % 4 by omega]; exact e2
    · rw [e5]
      have : ∃ v, tm = .var v ∧ 100000 ≤ v := by
        have := List.mem_of_getElem? e2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩
      obtain ⟨v, rfl, hv⟩ := this
      simp only [Term.eval, b5 v hv]
  · refine ⟨u, iu, k2, k1, a1, a2, a3, a4, .inr ⟨h, ?_⟩⟩
    have := List.mem_of_getElem? e2
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
    rw [e5, this]; rfl
  · obtain ⟨b1, b2, b3, b4, b5⟩ := back 2711 h (by decide) (by decide +kernel) (by decide)
    refine ⟨u, iu - 2, b1, b2, a1, a2, a3, b4, .inr ⟨b3, ?_⟩⟩
    have := List.mem_of_getElem? e2
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
    rw [e5, this]; rfl

/-- One standing a round. -/
theorem told_one {c n x y x' y' : Nat} {u u' : Thread k} {iu iu' : Nat} (h : Told8 W c n x y u iu) (h' : Told8 W c n x' y' u' iu') : u = u' ∧ iu = iu' := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨h1', -, h3', h4', h5', h6', h7'⟩ := h'
  obtain rfl : u = u' := thr_ext (h4.trans h4'.symm) (h5.trans h5'.symm) (by unfold ld at h3 h4 h3' h4'; have e1 : u.1.val = u'.1.val := h4.trans h4'.symm; rw [e1] at h3; omega)
  refine ⟨rfl, (W.way u).once_eq slotO h1 h1' ?_ ?_ (h6.trans h6'.symm)⟩
  · rcases h7 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show (W.st u iu).pc = _ from h] <;> simp
  · rcases h7' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show (W.st u iu').pc = _ from h] <;> simp

/-- **What a lane reads of a round's task.** -/
theorem read_task {t : Thread k} {i p x m a : Nat} (hx : (p, x, m, a) ∈ infos) (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) {j dj : Nat} (hj : j < m) (hdj : (Instr.dsts (line p).2)[j]? = some dj) (h8 : x + j < 8) :
    ∃ n y u iu, rnd W t i = n + 1 ∧ (W.st t (i + 1)).regs dj = some y ∧ Told8 W t.1 n (x + j) y u iu := by
  obtain ⟨-, n, hn, h⟩ := info hx hi hd hp hpc
  obtain ⟨w, y, dj', hw, h1, h2, h3⟩ := h j hj
  obtain rfl := Option.some.inj (h2.symm.trans hdj)
  obtain ⟨u, iu, h4⟩ := task_word hw h1 h8
  exact ⟨n, y, u, iu, hn, h3, h4⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.read_task
