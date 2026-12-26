import Kernels.MegaMoeEightGpus.SlotP
import Kernels.MegaMoeEightGpus.PubT

/-! # A round's task, word by word: what a lane reads of it is what the scheduler told -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines that tell a half of a task, each with the line of its first half. -/
def halves : List (Nat × Nat) := [(1199, 1199), (2703, 2703), (3107, 3107), (3203, 3203), (3229, 3229), (1203, 1199), (2707, 2703), (3109, 3107), (3207, 3203), (3231, 3229)]
/-- A half's words are its part of the row, and mean the same where the first half stood. -/
theorem halves_ok : (halves.all fun (p, q) => (taskT8.any fun (q', T) => Nat.beq q' q && decide (storesT p = ((T.drop (4 * half p)).take 4).map some) && T.all (·.avoids (ans q 0) (ans p 8))) && Nat.ble q p && Nat.ble (headOf p) q && Nat.blt p len &&
    (List.range (p - q)).all fun j => !schedTurns.any (Nat.beq (q + j))) = true := by decide +kernel
theorem halves_all : ∀ p ∈ fillsS, ∃ q, (p, q) ∈ halves := by
  have : ∀ p ∈ fillsS, ∃ x ∈ halves, x.1 = p := by decide
  exact fun p h => by obtain ⟨⟨_, q⟩, h1, rfl⟩ := this p h; exact ⟨q, h1⟩

namespace World
/-- **A write of a task's word stores the word of the telling line's row.** -/
theorem task_word {c n x y : Nat} {w : W.E} (h : W.SlotW c n x w) (hy : W.H.wv w = .num y) (hx : x < 8) : ∃ u iu, W.Told8 c n x y u iu := by
  obtain ⟨u, iu, i0, y', k1, k2, a1, -, a2, a3, a4, k3, k4, -, k5, a, xs, mb', b, k6, k7, v, k8, k9⟩ := h
  obtain rfl : y' = y := by
    have : W.H.wv w = .num y' := by simp [Exec.wv, k5, Exec.acc?]
    rw [hy] at this; cases this; rfl
  obtain ⟨q, hq⟩ := halves_all _ (fillS_mem.1 k3)
  have h1 := List.all_eq_true.1 halves_ok _ hq
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h1
  obtain ⟨⟨q', T⟩, hT, h7⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h7
  obtain ⟨⟨rfl, h7⟩, h8⟩ := h7
  have h7 : storesT (W.pc u iu) = _ := h7
  unfold storesT at h7
  rw [k6] at h7
  have h7 : xs.map (rd (bankAt (W.pc u iu))) = ((T.drop (4 * half (W.pc u iu))).take 4).map some := h7
  have e1 : (((T.drop (4 * half (W.pc u iu))).take 4).map some)[x % 4]? = some (rd (bankAt (W.pc u iu)) b) := by rw [← h7, List.getElem?_map, k7]; rfl
  rw [List.getElem?_map] at e1
  obtain ⟨tm, e2, e3⟩ := Option.map_eq_some_iff.1 e1
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 4 * half (W.pc u iu) + x % 4 = x by omega] at e2
  have N := W.nx (List.getElem?_eq_getElem k2)
  have e4 := rd_ok N.win N.lt32 N.on.2 e3.symm
  rw [k8] at e4
  have T' := W.way u
  have hv : tm.avoids (ans q' 0) (ans (W.pc u iu) 8) = true := List.all_eq_true.1 h8 _ (List.mem_of_getElem? e2)
  have e5 := T'.still' (q := q') k2.le (p := W.pc u iu) rfl h5 h4 h3 hv
  have back : W.pc u (iu - (W.pc u iu - q')) = q' ∧ iu - (W.pc u iu - q') < (W.runs u).length ∧ W.tn u (iu - (W.pc u iu - q')) = n := by
    rcases Nat.eq_or_lt_of_le h3 with h9 | h9
    · rw [show W.pc u iu - q' = 0 by omega, Nat.sub_zero]; exact ⟨h9.symm, k2, a4⟩
    · obtain ⟨m1, m2, m3, -⟩ := T'.at_ (q := q') k2.le (p := W.pc u iu) rfl h5 h4 h9
      refine ⟨m2, m3, ?_⟩
      rw [← a4]; refine (turns_same (Nat.sub_le ..) fun m h10 h11 => ?_).symm
      have m4 := (T'.at_ (q := W.pc u iu - (iu - m)) k2.le (p := W.pc u iu) rfl h5 (by omega) (by omega)).2.1
      rw [show iu - (W.pc u iu - (W.pc u iu - (iu - m))) = m by omega] at m4
      have h12 := List.all_eq_true.1 h6 (W.pc u iu - (iu - m) - q') (List.mem_range.2 (by omega))
      rw [show q' + (W.pc u iu - (iu - m) - q') = W.pc u iu - (iu - m) by omega] at h12
      rw [m4]; simpa using h12
  refine ⟨u, iu - (W.pc u iu - q'), back.2.1, k1.mono (Nat.sub_le ..), a1, a2, a3, back.2.2, T, tm, by rw [back.1]; exact hT, e2, ?_⟩
  rw [k9, Option.some.inj e4, e5]

/-- **What a lane reads of a round's task**: the word that the scheduler told in that turn. -/
theorem read_task {t : Thread k} {i p x m a : Nat} (hx : (p, x, m, a) ∈ infos) (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) (hpc : W.pc t i = p) {j dj : Nat} (hj : j < m) (hdj : (Instr.dsts (line p).2)[j]? = some dj) (h8 : x + j < 8) :
    ∃ n y u iu, rnd W t i = n + 1 ∧ (W.st t (i + 1)).regs dj = some y ∧ Told8 W t.1 n (x + j) y u iu := by
  obtain ⟨-, n, hn, h⟩ := info hx hi hd hp hpc
  obtain ⟨w, y, dj', hw, h1, h2, h3⟩ := h j hj
  obtain rfl := Option.some.inj (h2.symm.trans hdj)
  obtain ⟨u, iu, h4⟩ := task_word hw h1 h8
  exact ⟨n, y, u, iu, hn, h3, h4⟩
end World
end Lachesis.MegaMoeEightGpus
