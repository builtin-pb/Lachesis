import Kernels.MegaMoe.RestA

/-! # Every row with an expert is put into the pool

The rows of an expert are listed in its table, one at each place below its total; each number below the totals is some lane's turn, in which it reads the row listed there and keeps it until it has put it at its place. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {N : Nat → Nat}

namespace World
/-- **Every row with an expert is put into the pool.** -/
theorem Ended.taken (E : W.Ended) (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {x : Nat} (h1 : x < rows k) (h2 : C.expert x < 16) : ∃ p, W.At p x := by
  have TN := told_all_right W
  have hR := (out_room W).2.2.2
  -- all lanes have been through the second pass
  have H : ∀ u : Thread k, wp u < 4 → ∃ i < (W.runs u).length, W.Past u i ∧ 340 ≤ W.pc u i ∧ W.pc u i < 395 := fun u hu => by
    have h3 := a364
    rw [Bool.and_eq_true] at h3
    obtain ⟨i, hi, hpc⟩ := E.visits (t := u) h3.1 rfl (mask_low hu) shuns_nil
    exact ⟨i, hi, E.past u i, by omega, by omega⟩
  have listed : ∀ {r s : Nat}, Puts W r s → W.Listed (C.expert r) s r := fun {r s} ⟨u, i, a, g1, g2, g3, g4, g5, g6⟩ => ⟨u, i, a, g1, g2, rfl, g5, g3, g4, by rw [g2, g5] at g6; exact g6⟩
  obtain ⟨s, hs1, hs2⟩ := puts_there H h1 h2
  have hxl := listed hs1
  have hcs := cum_succ (rowsOf C (rows k)) (e := C.expert x) (by omega)
  -- its number's turn has come
  obtain ⟨p, f, seat⟩ : ∃ p f, Seat (rowsOf C (rows k)) (cum (rowsOf C (rows k)) (C.expert x) + s) p f := ⟨_, _, C.expert x, by omega, Nat.le_add_right _ _, by omega, rfl, rfl⟩
  obtain ⟨v, v1, v2, v3⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, m, hz, haft⟩ := last_exit told_all_right hx hc v2
  obtain ⟨ua, ia, a, y, hpc, hpl, hev, -⟩ := add_over TN.toLanes hz haft (by simp [Exec.tcgen05, hz]) seat
  have hA : ∃ y, W.At p y := by
    rcases hpc with h | h
    · exact ⟨_, ua, ia, in_run hev, E.past ua ia, .inl ⟨h, by rw [← hpl, place, ite_eq_left h], rfl⟩⟩
    · exact ⟨_, ua, ia, in_run hev, E.past ua ia, .inr ⟨h, by rw [← hpl, place, ite_eq_right (by omega)], rfl⟩⟩
  -- and the row put there is the one listed
  obtain ⟨y, hA⟩ := hA
  obtain ⟨R, f', e, s', g1, g2, g3, g4, g5⟩ := hA.listed
  have g6 := (g1.exp TN.each seat).1
  obtain ⟨rfl, rfl⟩ : e = C.expert x ∧ s' = s := cum_one (by omega) (by omega) g4 hs2 (g2.symm.trans g6)
  rw [listed_one hxl g5]; exact ⟨p, hA⟩
end World
end Lachesis.MegaMoe
