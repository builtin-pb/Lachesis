import Kernels.MegaMoe.TaskI
import Kernels.MegaMoe.Gate
import Kernels.MegaMoe.Others

/-! # Nobody waits for ever -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The lines at which a warp meets. -/
def meetLs : List Nat := (List.range len).filter fun p => (line p).2.mask.isSome
/-- The line at which a lane's mates wait for it. -/
def hdOf (q : Nat) : Nat := bif together q then q else joinAt q
/-- The scheduler's lines from the gates to the end of the round. -/
def gated (p : Nat) : Bool := Nat.ble 2674 p && !(Nat.ble 2693 p && Nat.blt p 2700)
/-- Where a scheduler's lane may stand for good; that it comes back before the gates only past line 2692; and that no line before them is with one behind them. -/
theorem sched_lines : (∀ p ∈ standLs, (roleAt p).testBit 14 = true → p ∈ [119, 146, 241, 1199] ∨ p ∈ taskLs ∨ 2674 ≤ p) ∧
    ((List.range len).all fun p => !(roleAt p).testBit 14 || !gated p || Nat.beq p 2692 || (Warp.succs p (line p).1 (line p).2).all gated) = true ∧
    (standLs.all fun p => !(roleAt p).testBit 14 || Nat.blt p 2674 || (List.range len).all fun q => !(Nat.blt q 24 || (roleAt q).testBit 14) || gated q || !Nat.beq (hdOf q) (hdOf p)) = true ∧ 2692 ∉ standLs := by decide +kernel

namespace World
/-- How often a lane has met. -/
theorem meets_sum {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → (W.st t i).meets = cntL meetLs (W.st t) i
  | 0, _, _ => by rw [(W.tape t).start.1]; rfl
  | i + 1, hi, hp => by
    have hr := List.getElem?_eq_getElem (show i < (W.runs t).length by omega)
    have N := W.nx hr
    have ih := meets_sum (t := t) (i := i) (by omega) (hp.mono (Nat.le_succ i))
    simp only [cntL]
    by_cases hm : (line (W.st t i).pc).2.mask.isSome
    · rw [N.counts hm (W.all_good hr hm (hp i (Nat.lt_succ_self i)) (hp.mono (Nat.le_succ i))), ih, ite_eq_left (show (W.st t i).pc ∈ meetLs from List.mem_filter.2 ⟨List.mem_range.2 N.lt, hm⟩)]
    · rw [N.meets0 (by simpa using hm), ih, ite_eq_right (show (W.st t i).pc ∉ meetLs from fun h => hm (List.mem_filter.1 h).2), Nat.add_zero]
theorem cntL_le {st st' : Nat → State} {i j : Nat} : ∀ {L : List Nat}, L.Nodup → (∀ K ∈ L, cnt st K i ≤ cnt st' K j) → cntL L st i ≤ cntL L st' j
  | [], _, _ => by rw [cntL_none, cntL_none]
  | K :: L, h, h1 => by
    rw [List.nodup_cons] at h
    rw [cntL_head h.1, cntL_head h.1]
    exact Nat.add_le_add (h1 K (.head _)) (cntL_le h.2 fun K' h' => h1 K' (.tail _ h'))

/-- **No run stops for good.** -/
theorem stopped_not (S : W.Stopped) : False := by
  have R : ∀ W : World k d C, Totals W (rowsOf C (rows k)) := told_all_right
  have ro : ∀ {t : Thread k} {i : Nat}, wp t = 7 → rk t = 0 → i < (W.runs t).length → W.Past t i → 24 ≤ W.pc t i → (roleAt (W.pc t i)).testBit 14 = true := fun {t i} h7 h0 hi hp h24 => by
    have := role hi hp h24; rwa [h7, h0] at this
  -- a scheduler's lane that halts elsewhere than at a meeting halts at the gates or behind them
  have real : ∀ {t i j a}, wp t = 7 → rk t = 0 → W.Halts t i j a → ¬W.AtMeet t i a → 2674 ≤ W.pc t i := fun {t i j a} h7 h0 h hno => by
    have hs : W.Stands t i := .inl ⟨j, a, h, hno⟩
    have hp := stands_in hs
    rcases sched_lines.1 _ hp (ro h7 h0 h.lt h.past ((by decide : ∀ p ∈ standLs, 24 ≤ p) _ hp)) with h1 | h1 | h1
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1 | h1 | h1 | h1
      · exact not_open S R (by simp [h1]) ⟨j, a, h, hno⟩
      · exact not_open S R (by simp [h1]) ⟨j, a, h, hno⟩
      · exact not_open S R (by simp [h1]) ⟨j, a, h, hno⟩
      · exact no_1199 S R h1 ⟨j, a, h, hno⟩
    · rcases gates_only S _ _ ⟨h1, j, a, h, hno⟩ rfl rfl with ⟨n, hg⟩ | ⟨hc, -⟩
      · rcases hg.2.1 with h2 | h2 <;> omega
      · exact absurd h7 hc.2
    · exact h1
  have all : ∀ {t i j a}, wp t = 7 → rk t = 0 → W.Halts t i j a → 2674 ≤ W.pc t i := fun {t i j a} h7 h0 h => by
    by_cases hat : W.AtMeet t i a
    swap
    · exact real h7 h0 h hat
    obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S R _ h hat rfl
    have u7 : wp u = 7 := g1.2 ▸ h7
    have u0 : rk u = 0 := by unfold rk at *; rwa [← g1.1]
    have hu := real u7 u0 g2 g3
    have hus := stands_in (W := W) (t := u) (i := iu) (.inl ⟨ju, au, g2, g3⟩)
    obtain ⟨hm, e, j', s, v, he⟩ := h.met hat
    by_contra hlt
    -- the mate stands where this lane has been with it, behind the gates
    have hle : (W.st u iu).meets ≤ (W.st t i).meets := by
      rw [meets_sum g2.lt.le g2.past, meets_sum h.lt.le h.past]
      exact cntL_le (List.Nodup.filter _ List.nodup_range) fun K hK => g4 K (meets_tog (List.mem_range.1 (List.mem_filter.1 hK).1) (List.mem_filter.1 hK).2)
    obtain ⟨j0, hj0, G⟩ := behind g1 h.lt g2.lt.le h.past g2.past hm hle
    have hdo : ∀ {q j : Nat}, q < len → Hd j q → hdOf q = j := fun {q j} hq h => by
      unfold hdOf
      rcases h with ⟨rfl, h⟩ | ⟨h, h'⟩ | h
      · rw [h]; rfl
      · rw [h]; exact h'
      · omega
    have hj0l : j0 < (W.runs t).length := hj0.trans_lt h.lt
    have rt : ∀ {m : Nat}, m < (W.runs t).length → m ≤ i → 24 ≤ W.pc t m → (roleAt (W.pc t m)).testBit 14 = true := fun h1 h2 => ro h7 h0 h1 (h.past.mono h2)
    have hback : gated (W.pc t j0) = true := by
      by_contra hc
      obtain ⟨q, q1, q2⟩ := G.hd
      have h1 := List.all_eq_true.1 sched_lines.2.2.1 _ hus
      rw [ro u7 u0 g2.lt g2.past (by omega)] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, blt_dec, decide_eq_true_eq] at h1
      have h2 := List.all_eq_true.1 (h1.resolve_left (by omega)) (W.pc t j0) (List.mem_range.2 ((W.way t).pc_lt hj0l))
      rw [show gated (W.pc t j0) = false from by simpa using hc, show hdOf (W.pc t j0) = hdOf (W.pc u iu) from (hdo ((W.way t).pc_lt hj0l) q1).trans (hdo ((W.way u).pc_lt g2.lt) q2).symm, Nat.beq_refl] at h2
      by_cases h24 : W.pc t j0 < 24
      · simp [h24] at h2
      · rw [rt hj0l hj0 (by omega), Bool.or_true] at h2; simp at h2
    -- so it has met its warp at line 2692 since, and the mate not
    have hpass : ∃ m, j0 ≤ m ∧ m < i ∧ W.pc t m = 2692 := by
      by_contra hc
      push Not at hc
      have low : ∀ {p}, gated p = true → 2674 ≤ p := fun h => by simp only [gated, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h; exact h.1
      have : ∀ m, j0 ≤ m → m ≤ i → gated (W.pc t m) = true := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => exact fun _ => hback
        | succ m hm ih =>
          intro hmi
          have h1 := ih (by omega)
          have hml : m < (W.runs t).length := by have := h.lt; omega
          have h2 := List.all_eq_true.1 sched_lines.2.1 _ (List.mem_range.2 ((W.way t).pc_lt hml))
          rw [show (roleAt (W.st t m).pc).testBit 14 = true from rt hml (by omega) (by have := low h1; omega), show gated (W.st t m).pc = true from h1] at h2
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at h2
          rcases (W.way t).goes hml with h3 | ⟨h3, -⟩
          · change gated (W.st t (m + 1)).pc = true; rw [h3]; decide
          · exact List.all_eq_true.1 (h2.resolve_left (hc m hm (by omega))) _ h3
      exact hlt (low (this i hj0 le_rfl))
    obtain ⟨m, m1, m2, m3⟩ := hpass
    have c1 := no_ahead (K := 2692) g2 (fun h => sched_lines.2.2.2 (h ▸ hus)) (by decide +kernel) ⟨g1.1.symm, g1.2.symm⟩ he (by simp [Exec.tcgen05, he])
    have c2 := G.cnt 2692 (by decide +kernel)
    have c3 := (W.way t).cnt_mono (K := 2692) m1
    have c4 := (W.way t).cnt_mono (K := 2692) (show m + 1 ≤ i from m2)
    simp only [cnt, show (W.st t m).pc = 2692 from m3, ite_true] at c4
    omega
  obtain ⟨t, i, j, a, h, hno, hp⟩ := only_tasks S
  have gate : ∀ {u iu n}, W.Real u iu → W.AtGate u iu n → False := fun {u iu n} hu hg => by
    obtain ⟨-, j, a, h, -⟩ := hu
    have := no_gate S R (fun {_ _ _ _} => all) hg.1.1 hg.1.2 h
    rcases hg.2.1 with h1 | h1 <;> omega
  rcases gates_only S _ _ ⟨hp, j, a, h, hno⟩ rfl rfl with ⟨n, hg⟩ | ⟨-, -, u, iu, hu, -, hg⟩
  · exact gate ⟨hp, j, a, h, hno⟩ hg
  · exact gate hu hg
end World

/-- **The kernel never hangs.** -/
theorem no_hang (h : Setup k d C) : ¬(k.prog d).Hangs := fun hh => by
  obtain ⟨W, S⟩ := stopped_of h (fun W => World.told_all_right W) hh
  exact World.stopped_not S
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.no_hang
