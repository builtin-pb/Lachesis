import Kernels.MegaMoeEightGpus.TaskI
import Kernels.MegaMoeEightGpus.Others
import Kernels.MegaMoeEightGpus.Every
import Kernels.MegaMoeEightGpus.More

/-! # Nobody waits for ever

A program that hangs has a run in which the eight kernels of one call have stopped, one with a thread that halts (`stopped_of`). Before a kernel waits for any other it has told all ranks its counts, its rows and that they are there (`Stopped.said`); so all of that is there for each, and what else a kernel waits for in its pulls and among its tasks is its own (`no_task`). So each rank tells the others that their results are there (`done_all`) and that it leaves (`leave_all`), and nobody waits (`nobody`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem begun_text : domOk 23 [(24, 6503)] = true ∧ (line 23).2.mask.isSome = true := by decide +kernel
/-- That a mover comes to the end of the ranks' announcing, by line. -/
theorem told_text : (tabX 255 [] [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 486, 0), (486, 1088, 1), (6486, 6492, 1)] [(485, 1)] && aheadOk 255 [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 486, 0), (486, 1088, 1), (6486, 6492, 1)] 485 [119, 146, 278, 319, 440]) = true ∧ together 485 = true ∧ 485 ∉ standLs := by decide +kernel

namespace World
variable {k : Job} {C : Calls} {W : World k C}
/-- A kernel that has stopped has begun. -/
theorem Stopped.begun (S : W.Stopped) : Begun W := by
  obtain ⟨t, -⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨u, i, -, hs⟩ := some_stands S t
  obtain ⟨j, h1, h2, -⟩ := (W.way u).since_dom begun_text.1 hs.lt.le (winOne.2 (stand_lt hs)) (stand_lt hs).2
  have h2 : W.pc u j = 23 := h2
  obtain ⟨_, _, e, y, he, -⟩ := mate_met (u := u) (t := u) ⟨rfl, rfl⟩ (h1.trans hs.lt) (hs.past.mono h1) (by rw [h2]; exact begun_text.2)
  exact ⟨e, u, by simp [Exec.thOf, he]⟩

/-- **Before it waits for another rank a kernel has told each what it has for it.** -/
theorem Stopped.said (S : W.Stopped) (U : W.X.Each Uses) (B : Begins W) (d : Fin 8) (e : Fin 48) :
    (∃ a, W.X.ranks.announce k.j W.me d e a) ∧ (∃ a, (W.X.letters (Run.counts C)).put (d, e, W.me) k.j a) ∧ ∀ s : Fin 17280, s < C.sent k.j k.r d e → ∃ a, (W.X.letters (Run.slots C)).put (d, e, W.me, s) k.j a := by
  have Kn : Experts W := experts U
  obtain ⟨h1, h2⟩ := announced_there S U B Kn (d := d) (e := e)
  refine ⟨h1, h2, fun s hs => slot_all U B Kn (fun u hu => ?_) hs⟩
  obtain ⟨F, f1, f2, f3⟩ := all_pass S (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') told_text.2.1 (fun {t i} hw hs => by
    rcases stand_ahead told_text.1 (mask_low hw) shuns_nil hs (fun hr h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h
      · exact not_open S (by simp [h]) hr
      · exact not_open S (by simp [h]) hr
      · exact not_open S (by simp [h]) hr
      · exact no_280 S h hr
      · exact no_310 S h hr) with h | ⟨h, -⟩
    · exact h
    · have := stands_in hs; rw [h] at this; exact absurd this told_text.2.2) u hu
  obtain ⟨j, j1, j2, -⟩ := (W.way u).nth f3
  have j2 : W.pc u j = 485 := j2
  exact ⟨j, by omega, f2.mono j1.le, by omega, by omega⟩
end World

variable {S : Launches} {C : Calls}
/-- **No program of the contract hangs.** -/
theorem no_hang (h : Hosts C S) : ¬S.prog.Hangs := fun hh => by
  have hlen : S.launches.length = 16 * C.rows.length := by obtain ⟨_, hc, -⟩ := h; exact hc.calls.2
  obtain ⟨X, j, stop, κ0, h0, hj0, t0, i0, j0, a0, hh0⟩ := stopped_of h (fun W hf t hp hl => World.goes (fun W => Run.all_sums W) (fun W => W.X.all_counted) W hf t hp hl)
    (fun X κ hk => X.ksetup hk (by unfold rankOf; omega)) hh
  have hlt : ∀ r : Fin 8, kernel j r < S.launches.length := fun r => by
    have h1 := κ0.isLt
    have h2 := r.isLt
    unfold kernel; unfold callOf at hj0; omega
  -- the eight kernels of the call
  let κ (r : Fin 8) : Fin S.launches.length := ⟨kernel j r, hlt r⟩
  have hs (r : Fin 8) : Setup ⟨S, κ r⟩ C := X.ksetup rfl r.isLt
  let W (r : Fin 8) : World ⟨S, κ r⟩ C := X.at (hs r)
  have ej : ∀ r, (⟨S, κ r⟩ : Job).j = j := fun r => (kernel_call r.isLt).1
  have er : ∀ r, (⟨S, κ r⟩ : Job).r = r.val := fun r => by
    change kernel j r.val % 16 - 8 = r.val
    have := r.isLt; unfold kernel; omega
  have em : ∀ r, (W r).me = r := fun r => Fin.ext (er r)
  have St : ∀ r, (W r).Stopped := fun r => stop (κ r) (hs r) (kernel_call r.isLt).1
  have Bn : ∀ r, Begins (W r) := fun r => X.all_begins _ _ (St r).begun
  have said := fun r => (St r).said X.all_uses (Bn r)
  have Sk : ∀ r, (W r).Stuck := fun r =>
    { toStopped := St r
      tot := Run.all_totals (W r)
      told := World.told_all (Run.all_sums (W r)) X.all_counted
      opened := X.all_opened _ _ (St r).begun
      uses := X.all_uses
      experts := World.experts X.all_uses
      lone := X.all_lone
      countsP := X.all_counts
      slotsP := X.all_slots
      sums := fun e q => by
        have := (said q r e).1
        rw [ej, em] at this ⊢; exact this
      counts := fun e q => by
        have := (said q r e).2.1
        rw [ej, em] at this ⊢; exact this
      slots := fun e q s hs => by
        have := (said q r e).2.2 s (by rw [ej, er] at hs ⊢; exact hs)
        rw [ej, em] at this ⊢; exact this }
  have T : ∀ r {t : Thread ⟨S, κ r⟩} {i : Nat}, (W r).pc t i ∈ taskLs → ¬(W r).Rests t i := fun r => World.no_task (Sk r)
  have D : ∀ r s, ∃ a, X.ranks.done (⟨S, κ r⟩ : Job).j s (W r).me a := fun r s => by
    have := World.done_all (Sk s) (T s) r
    rw [ej, em] at this ⊢; exact this
  have Lv : ∀ r s, ∃ a, X.ranks.leave (⟨S, κ r⟩ : Job).j s (W r).me a := fun r s => by
    have := World.leave_all (Sk s) (T s) r
    rw [ej, em] at this ⊢; exact this
  -- the one that halts is among them
  obtain ⟨r0, rfl⟩ : ∃ r, κ r = κ0 := by
    refine ⟨⟨rankOf κ0.val, by unfold rankOf; omega⟩, Fin.ext ?_⟩
    have hn : κ0.val = kernel (κ0.val / 16) (κ0.val % 16 - 8) := (X.at h0).set.number
    change kernel j (rankOf κ0.val) = κ0.val
    unfold kernel at hn ⊢; unfold rankOf; unfold callOf at hj0; omega
  exact World.nobody (Sk r0) (T r0) (D r0) (Lv r0) hh0
end Lachesis.MegaMoeEightGpus
