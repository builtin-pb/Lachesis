import Kernels.MegaMoeEightGpus.UnTab
import Kernels.MegaMoeEightGpus.Follow

/-! # The certificate holds at every line -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

def headU (p : Nat) : Bool := match cutOf p with
  | some B => un.scanU B.may 400 p B.bank B.stop
  | none => false

theorem unif0 : (headList.take 100).all headU = true := by decide +kernel
theorem unif1 : ((headList.drop 100).take 100).all headU = true := by decide +kernel
theorem unif2 : (headList.drop 200).all headU = true := by decide +kernel

/-- Every line lies on the stretch of the last head before it. -/
def cover : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, p, stop => match cutOf p with
    | some B => Nat.ble p B.stop && cover n (p + 1) B.stop
    | none => Nat.ble p stop && cover n (p + 1) stop

theorem covers : cover 6502 0 0 = true := by decide +kernel

theorem cover_scan : ∀ (n p stop : Nat), cover n p stop = true → p + n = 6502 → (cutOf p = none → 0 < p ∧ ∃ f, un.scanU (mayAt p) f p (bankAt p) stop = true) → ∀ q, p ≤ q → q < 6502 → un.lineU q (bankAt q) (mayAt q) = true
  | 0, p, _, _, h2, _, q, h4, h5 => by omega
  | n + 1, p, stop, h1, h2, h3, q, h4, h5 => by
    have hp : p < len := by unfold len; omega
    obtain ⟨stop', h6, h7, f, h8⟩ : ∃ stop', cover n (p + 1) stop' = true ∧ p ≤ stop' ∧ ∃ f, un.scanU (mayAt p) f p (bankAt p) stop' = true := by
      unfold cover at h1
      cases hc : cutOf p with
      | some B =>
        rw [hc] at h1
        simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
        have hm := List.all_eq_true.1 heads_all p (List.mem_range.2 hp)
        rw [hc] at hm
        have hm : p ∈ headList := by simpa using hm
        have hu : headU p = true := by
          have e : headList = headList.take 100 ++ ((headList.drop 100).take 100 ++ headList.drop 200) := by decide +kernel
          rw [e] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.all_eq_true.1 unif0 p hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.all_eq_true.1 unif1 p hm
          · exact List.all_eq_true.1 unif2 p hm
        obtain ⟨rfl, -⟩ := head_ok hp hc
        exact ⟨B.stop, h1.2, h1.1, 400, by rw [bankAt_cut hc, mayAt_cut hc]; simpa [headU, hc] using hu⟩
      | none =>
        rw [hc] at h1
        simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
        exact ⟨stop, h1.2, h1.1, (h3 hc).2⟩
    cases f with
    | zero => cases h8
    | succ f =>
      simp only [Un.scanU, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h8
      by_cases hq : q = p
      · subst hq; exact h8.1
      · refine cover_scan n (p + 1) stop' h6 (by omega) (fun hn => ⟨by omega, ?_⟩) q (by omega) h5
        rcases h8.2 with h9 | h9
        · exfalso
          have : p + 1 < 6502 := by omega
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          unfold cover at h6; rw [hn] at h6
          simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h6; omega
        · exact ⟨f, by rw [bankAt_next hn, mayAt_next hn]; exact h9⟩

/-- **The certificate holds at every line** (the text's last stands behind an `exit`, where no thread comes). -/
theorem line_unif {p : Nat} (hp : p < len) : un.lineU p (bankAt p) (mayAt p) = true := by
  have hp : p < 6505 := hp
  by_cases h : p < 6502
  · exact cover_scan 6502 0 0 covers (by omega) (fun h => absurd h (by decide +kernel)) p (Nat.zero_le _) h
  · obtain rfl | rfl | rfl : p = 6502 ∨ p = 6503 ∨ p = 6504 := by omega
    all_goals decide +kernel

/-- A line's answers past its registers are no numbers that lanes share. -/
def extraAt (p : Nat) : Bool := (List.range 8).all fun k => !sharedVar (ans p k) || Nat.blt k (Instr.dsts (line p).2).length
theorem extra0 : ((List.range 814).all fun j => Nat.ble len (0 + j) || extraAt (0 + j)) = true := by decide +kernel
theorem extra1 : ((List.range 814).all fun j => Nat.ble len (814 + j) || extraAt (814 + j)) = true := by decide +kernel
theorem extra2 : ((List.range 814).all fun j => Nat.ble len (1628 + j) || extraAt (1628 + j)) = true := by decide +kernel
theorem extra3 : ((List.range 814).all fun j => Nat.ble len (2442 + j) || extraAt (2442 + j)) = true := by decide +kernel
theorem extra4 : ((List.range 814).all fun j => Nat.ble len (3256 + j) || extraAt (3256 + j)) = true := by decide +kernel
theorem extra5 : ((List.range 814).all fun j => Nat.ble len (4070 + j) || extraAt (4070 + j)) = true := by decide +kernel
theorem extra6 : ((List.range 814).all fun j => Nat.ble len (4884 + j) || extraAt (4884 + j)) = true := by decide +kernel
theorem extra7 : ((List.range 814).all fun j => Nat.ble len (5698 + j) || extraAt (5698 + j)) = true := by decide +kernel
theorem extra {p : Nat} (hp : p < len) : extraAt p = true := by
  have hp : p < 6505 := hp
  have key : ∀ {q}, p / 814 = q → ((List.range 814).all fun j => Nat.ble len (814 * q + j) || extraAt (814 * q + j)) = true → extraAt p = true := fun {q} hq h => by
    have := List.all_eq_true.1 h (p % 814) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
    rw [show 814 * q + p % 814 = p by omega, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at this
    exact this.resolve_left (by unfold len; omega)
  obtain h | h | h | h | h | h | h | h : p / 814 = 0 ∨ p / 814 = 1 ∨ p / 814 = 2 ∨ p / 814 = 3 ∨ p / 814 = 4 ∨ p / 814 = 5 ∨ p / 814 = 6 ∨ p / 814 = 7 := by omega
  exacts [key h extra0, key h extra1, key h extra2, key h extra3, key h extra4, key h extra5, key h extra6, key h extra7]

/-- The forms a line has. -/
def shapeOk : Line → Bool
  | (none, .bra _) | (some (_, true), .bra _) | (none, .exit) | (none, .trap) => true
  | (_, i) => plain i && (i.mask.isSome || !i.holds)
theorem shapes : ((List.range len).all fun p => shapeOk (line p)) = true := by decide +kernel
theorem shape {p : Nat} (hp : p < len) : shapeOk (line p) = true := List.all_eq_true.1 shapes p (List.mem_range.2 hp)

end Lachesis.MegaMoeEightGpus
