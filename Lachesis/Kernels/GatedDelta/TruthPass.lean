import Kernels.GatedDelta.TruthMap

/-! # Where a lane has been

A stretch with its ways in: a lane there came by one of them and has not left since. A stretch
that is passed in turn is passed line by line. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t : Thread k} {n i j : Nat} {r : Rec}

theorem since {I X : List (Nat × Nat)} (hc : closed I X = true) (h0 : inS I 0 = false) :
    ∀ {i}, i ≤ (H.runs t).length → (H.st t i).pc < Site.length → inS I (H.st t i).pc = true →
      ∃ s < i, ((H.st t s).pc, (H.st t (s + 1)).pc) ∈ X ∧ ∀ j, s < j → j ≤ i → inS I (H.st t j).pc = true
  | 0, _, _, hi => by rw [(H.st_tape t).zero] at hi; exact absurd h0 (by rw [show inS I 0 = true from hi]; simp)
  | i + 1, hi, hlt, hq => by
    have T := H.st_tape t
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have hp := T.lt H.setup hr
    rcases (T.went H.setup hr).goes with hg | hg
    · rcases closed_in hc hp hg hq with h1 | h1
      · obtain ⟨s, h2, h3, h4⟩ := since hc h0 (i := i) (by omega) hp h1
        refine ⟨s, by omega, h3, fun j h5 h6 => ?_⟩
        rcases h6.lt_or_eq with h | rfl
        · exact h4 j h5 (by omega)
        · exact hq
      · exact ⟨i, by omega, h1, fun j h5 h6 => by rw [show j = i + 1 by omega]; exact hq⟩
    · rw [hg, H.setup.length t] at hlt; omega

/-- What has been left for good. -/
theorem left {I : List (Nat × Nat)} (hc : closed I [] = true) (h : inS I (H.st t i).pc = false) :
    ∀ {j}, i ≤ j → j ≤ (H.runs t).length → (H.st t j).pc < Site.length → inS I (H.st t j).pc = false := by
  intro j
  induction j with
  | zero => intro h1 _ _; rwa [show i = 0 by omega] at h
  | succ j ih =>
    intro h1 h2 h3
    rcases h1.lt_or_eq with h1 | rfl
    · have T := H.st_tape t
      have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
      have hp := T.lt H.setup hr
      by_contra hq
      rcases (T.went H.setup hr).goes with hg | hg
      · rcases closed_in hc hp hg (by simpa using hq) with h4 | h4
        · rw [ih (by omega) (by omega) hp] at h4; cases h4
        · cases h4
      · rw [hg, H.setup.length t] at h3; omega
    · exact h

/-- From a line on, in turn. -/
theorem walk {s p q : Nat} (h0 : (H.st t (s + 1)).pc = p) (hs : s < i) (hq : (H.st t i).pc = q) (step : ∀ j, s < j → j < i → p ≤ (H.st t j).pc → (H.st t j).pc < q → (H.st t (j + 1)).pc = (H.st t j).pc + 1) :
    ∀ m, p + m ≤ q → s + 1 + m ≤ i ∧ (H.st t (s + 1 + m)).pc = p + m
  | 0, _ => ⟨hs, h0⟩
  | m + 1, h => by
    obtain ⟨h1, h2⟩ := walk h0 hs hq step m (by omega)
    have : s + 1 + m ≠ i := by rintro rfl; omega
    exact ⟨by omega, by rw [← Nat.add_assoc, step _ (by omega) (by omega) (by omega) (by omega), h2]; omega⟩

/-- A line whose predicate is known to be zero is no jump. -/
theorem falls (hr : (H.runs t)[i]? = some r) {p q c : Nat} (hp : (H.st t i).pc = p) (hl : line p = (some (c, true), .bra q)) (hv : (H.st t i).regs c = some 0) : (H.st t (i + 1)).pc = (H.st t i).pc + 1 := by
  rw [(branch hr hp hl hv).1, hp]; rfl

/-- The elected lane does not jump over what it is elected for. -/
theorem known_led (hn : n ≤ (H.runs t).length) (well : H.Well t n) (hL : leads k t) (p : Nat) {x q q' : Nat} {m : Src Nat}
    (h1 : line p = (none, .elect x q m)) (h2 : line (p + 1) = (none, .alu (.not 1) q' [.reg q]))
    (d1 : defsOf q = [p]) (d2 : defsOf q' = [p + 1])
    (side : (Nat.blt q regs && !inS (spanOf q) 0 && Nat.blt q' regs && !inS (spanOf q') 0 && Nat.blt (p + 2) Site.length && inS (spanOf q) (p + 1)) = true) : H.Known t n [(q', 0)] := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at side
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := side
  have K1 := (Known.nil (H := H) (t := t) (n := n)).elect hn well p h1 d1 (by simp [s1, s2])
  have K2 := K1.alu hn (p + 1) (ns := [if leads k t then 1 else 0]) h2 d2 (by simp [vals, opd]) (by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq]
    exact ⟨⟨⟨⟨⟨s3, s4⟩, rfl⟩, rfl⟩, by omega⟩, by simp [regsOf, s6]⟩)
  exact K2.pick q' (c := AluOp.apply (.not 1) [if leads k t then 1 else 0]) (by simp) (by rw [ite_eq_left hL]; decide) .nil

end History
end Lachesis.GatedDelta
