import Kernels.MegaMoe.OwnAdd
import Kernels.MegaMoe.OwnLastL

/-! # What the warps' own copies give the other parts -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **The barrier of a warp's own place for rows keeps the ring's rules** (`pullP`: phase `m` is turn `m`; the waits are lines 533, 551, 800, 819). -/
theorem pull_lone {N : Nat → Nat} (TN : Totals W N) {c w : Nat} (hw : w < 4) {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h242 : 242 ≤ W.pc t i) (hc : t.1.val = c) : ∃ z, Lone W c (205632 + 8 * w) (pullP W c w) z := by
  exact pull_rules TN hw he h242 hc
/-- **So do those of the last copy** (`lastP`; the wait is line 5626). -/
theorem last_lone {N : Nat → Nat} (TN : Totals W N) {c i : Nat} (hi : i < 16) {e : W.E} {t : Thread k} {i0 j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i0) j y) (h242 : 242 ≤ W.pc t i0) (hc : t.1.val = c) : ∃ z, Lone W c (205776 + 8 * i) (lastP W c i) z := by
  exact last_rules TN hi he h242 hc
/-- **Where a lane waits for its turn's rows, the arrival and the copies that bring them have been made**, though nothing of its own wait need have happened. -/
theorem pull_full {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ pullWait) : ∀ p < ((pullP W t.1 (wp t)).mode () (trn W t i)).slots, ∃ a, (pullP W t.1 (wp t)).arr () (trn W t i) p a := by
  exact pull_filled TN hi hp hpc
/-- So for the last copy, of slot `trnL % 2`. -/
theorem last_full {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5626) : ∀ p < ((lastP W t.1 (2 * (wp t - 8) + trnL W t i % 2)).mode () (trnL W t i / 2)).slots, ∃ a, (lastP W t.1 (2 * (wp t - 8) + trnL W t i % 2)).arr () (trnL W t i / 2) p a := by
  exact last_filled TN hi hp hpc
/-- What a wait for the turn's rows records, if anything. -/
theorem pull_waits {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ pullWait) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.acc ⟨mb t.1 (205632 + 8 * wp t), .read (.strong .relaxed .cta) (.test (.parity ((trn W t i + 1) % 2 == 0))) u0⟩], [.acc ⟨mb t.1 (205632 + 8 * wp t), .read (.strong .acquire .cta) (.wait (.parity ((trn W t i + 1) % 2 == 0))) u1⟩]], []⟩ := by
  exact pull_wait hi hp hpc hv
theorem last_waits {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5626) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) : 8 ≤ wp t ∧
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.acc ⟨mb t.1 (205776 + 8 * (2 * (wp t - 8) + trnL W t i % 2)), .read (.strong .relaxed .cta) (.test (.parity ((trnL W t i / 2 + 1) % 2 == 0))) u0⟩], [.acc ⟨mb t.1 (205776 + 8 * (2 * (wp t - 8) + trnL W t i % 2)), .read (.strong .acquire .cta) (.wait (.parity ((trnL W t i / 2 + 1) % 2 == 0))) u1⟩]], []⟩ := by
  exact ⟨tail_warp hi hp (by omega), last_wait hi hp hpc hv⟩
/-- **What the warp copied out in the turn is over when a lane adds its row**: the copying lane's wait for its group, at line 555 or 827, completes it, and is before the add. -/
theorem pulled_copy {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) {u : Thread k} {iu : Nat} {e0 w : W.E} {y0 : Ev Loc} {b : Access Loc W.E .unit} (hm : Mate u t) (hu : W.pc u iu ∈ [537, 804, 823]) (hn : trn W u iu = trn W t i)
    (h0 : W.H.ev e0 = .own u (u, iu) 0 y0) (hw : W.H.ev w = .unit e0 b) : ∃ f, W.H.CompletedBy w f ∧ (∀ t' r k' n, W.H.ev f ≠ .own t' r k' (.asyncWait (.groupRead n))) ∧ W.H.BasePath f a := by
  exact pulled_copy' TN ha hpc hm hu hn h0 hw
/-- **When a lane adds its row to the count, the row's bytes are in the pool**: a copy of its warp's, in this turn, has written them at the lane's place, and is over; and so is all else that the warp copied out in the turn, and the stores of the rows' scales, weights and origins. -/
theorem pulled {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) :
    (∃ (u : Thread k) (iu : Nat) (e0 w r : W.E) (fp : List Loc), Mate u t ∧ W.pc u iu ∈ [537, 804, 823] ∧ trn W u iu = trn W t i ∧ W.H.ev e0 = .own u (u, iu) 0 (.issue .bulkGroup) ∧ W.H.ev w = .unit e0 ⟨fp, .copy r⟩ ∧ W.H.BaseCause w a ∧
        ∀ x < 2048, ∃ l ∈ fp, k.allocLoc 1 (bufA k + (192314112 + 2048 * place W t i) + x) = some l) ∧
      (∀ {u : Thread k} {iu : Nat} {e0 w : W.E} {y0 : Ev Loc} {b : Access Loc W.E .unit}, Mate u t → W.pc u iu ∈ [537, 804, 823] → trn W u iu = trn W t i → W.H.ev e0 = .own u (u, iu) 0 y0 → W.H.ev w = .unit e0 b → W.H.BaseCause w a) ∧
      ∀ {u : Thread k} {iu ju : Nat} {e : W.E} {ye : Ev Loc}, Mate u t → W.pc u iu ∈ pullSt → trn W u iu = trn W t i → W.H.ev e = .own u (u, iu) ju ye → W.H.BasePath e a := by
  refine ⟨?_, fun hm hu hn h0 hw => ?_, fun hm hu hn he => stores_added ha hpc hm hu hn he⟩
  · have e : place W t i = plc W t i := by
      unfold place plc
      rcases hpc with h | h <;> rw [h] <;> rfl
    rw [e]; exact row_added TN ha hpc
  · obtain ⟨f, h1, -, h3⟩ := pulled_copy TN ha hpc hm hu hn h0 hw
    exact h1.reach.path h3
end World
end Lachesis.MegaMoe
