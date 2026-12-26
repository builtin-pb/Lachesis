import Kernels.MegaMoe.UnTab

/-! # The certificate holds at every line -/

namespace Lachesis.MegaMoe
open Front Flow Warp

set_option maxRecDepth 100000

def headU (p : Nat) : Bool := match cutOf p with
  | some B => un.scanU 400 p B.bank B.stop
  | none => false

theorem unif0 : ((headList.drop 0).take 125).all headU = true := by decide +kernel
theorem unif1 : ((headList.drop 125).take 125).all headU = true := by decide +kernel

/-- Every line lies on the stretch of the last head before it. -/
def cover : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, p, stop => match cutOf p with
    | some B => Nat.ble p B.stop && cover n (p + 1) B.stop
    | none => Nat.ble p stop && cover n (p + 1) stop

theorem covers : cover 5929 0 0 = true := by decide +kernel

theorem cover_scan : ∀ (n p stop : Nat), cover n p stop = true → p + n = 5929 → (cutOf p = none → 0 < p ∧ ∃ f, un.scanU f p (bankAt p) stop = true) → ∀ q, p ≤ q → q < 5929 → un.lineU q (bankAt q) = true
  | 0, p, _, _, h2, _, q, h4, h5 => by omega
  | n + 1, p, stop, h1, h2, h3, q, h4, h5 => by
    have hp : p < len := by unfold len; omega
    obtain ⟨stop', h6, h7, f, h8⟩ : ∃ stop', cover n (p + 1) stop' = true ∧ p ≤ stop' ∧ ∃ f, un.scanU f p (bankAt p) stop' = true := by
      unfold cover at h1
      cases hc : cutOf p with
      | some B =>
        rw [hc] at h1
        simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
        have hm := List.all_eq_true.1 heads_all p (List.mem_range.2 hp)
        rw [hc] at hm
        have hm : p ∈ headList := by simpa using hm
        have hu : headU p = true := by
          have e : headList = (headList.drop 0).take 125 ++ (headList.drop 125).take 125 := by decide +kernel
          rw [e] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact List.all_eq_true.1 unif0 p hm
          · exact List.all_eq_true.1 unif1 p hm
        obtain ⟨rfl, -⟩ := head_ok hp hc
        exact ⟨B.stop, h1.2, h1.1, 400, by rw [bankAt_cut hc]; simpa [headU, hc] using hu⟩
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
          have : p + 1 < 5929 := by omega
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          unfold cover at h6; rw [hn] at h6
          simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h6; omega
        · exact ⟨f, by rw [bankAt_next hn]; exact h9⟩

theorem line_unif {p : Nat} (hp : p < len) : un.lineU p (bankAt p) = true := by
  by_cases h : p < 5929
  · exact cover_scan 5929 0 0 covers (by omega) (fun h => absurd h (by decide +kernel)) p (Nat.zero_le _) h
  · obtain rfl : p = 5929 := by unfold len at hp; omega
    decide +kernel

theorem extra : ((List.range len).all fun p => (List.range 8).all fun k => Nat.blt k (Instr.dsts (line p).2).length || !sharedVar (ans p k)) = true := by decide +kernel

/-- The forms a line has. -/
def shapeOk : Line → Bool
  | (none, .bra _) | (some (_, true), .bra _) | (none, .exit) | (none, .trap) => true
  | (_, i) => plain i && (i.mask.isSome || !i.holds)
theorem shapes : ((List.range len).all fun p => shapeOk (line p)) = true := by decide +kernel
theorem shape {p : Nat} (hp : p < len) : shapeOk (line p) = true := List.all_eq_true.1 shapes p (List.mem_range.2 hp)

end Lachesis.MegaMoe
