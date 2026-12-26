import Kernels.MegaMoeEightGpus.Loop
import Kernels.MegaMoeEightGpus.Once
import Kernels.MegaMoeEightGpus.Truth

/-!
# The scheduler's turns

A turn of any of its four loops takes a free slot, a ticket and tells a task; `W.tn t i` counts those that a lane has ended (`schedTurns`). A loop that finds no ticket has waited for a slot and goes on, and the next loop waits for the same slot again. So before a turn's stores is a wait of the same turn (`waited`), and each line of a turn comes once in it (`once`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

theorem turns_succ {fl : List Nat} {i : Nat} : turns st fl (i + 1) = turns st fl i + bif fl.any (Nat.beq (st i).pc) then 1 else 0 := rfl
theorem turns_mono {fl : List Nat} {i j : Nat} (h : i ≤ j) : turns st fl i ≤ turns st fl j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · have := ih (by omega); rw [turns_succ]; omega
theorem turns_same {fl : List Nat} {i j : Nat} (hij : i ≤ j) (h : ∀ m, i ≤ m → m < j → fl.any (Nat.beq (st m).pc) = false) : turns st fl j = turns st fl i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · rw [turns_succ, h j (by omega) (by omega), ih (by omega) fun m h2 h3 => h m h2 (by omega)]; rfl
/-- The end of turn `n`. -/
theorem turns_nth {fl : List Nat} {n : Nat} : ∀ {i}, n < turns st fl i → ∃ j < i, fl.any (Nat.beq (st j).pc) = true ∧ turns st fl j = n
  | 0, h => by cases h
  | i + 1, h => by
    rw [turns_succ] at h
    by_cases h1 : n < turns st fl i
    · obtain ⟨j, h2, h3⟩ := turns_nth h1; exact ⟨j, by omega, h3⟩
    · cases h2 : fl.any (Nat.beq (st i).pc) with
      | true => rw [h2] at h; exact ⟨i, by omega, h2, by simp only [Bool.cond_true] at h; omega⟩
      | false => rw [h2] at h; simp only [Bool.cond_false] at h; omega

/-- The lines `S` hold all that follow one of `F` before one of `fl`, and none of `F` is among them. -/
def onceIn (fl F : List Nat) (S : List (Nat × Nat)) : Bool :=
  (F.all fun p => !fl.any (Nat.beq p) && !within S p && Nat.blt p tlen && (Warp.succs p (line p).1 (line p).2).all (within S)) &&
  S.all fun (a, b) => (List.range (b - a)).all fun j => fl.any (Nat.beq (a + j)) || (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all (within S)
/-- Every way to these lines passes one of `Ks`, and then only lines of these that are none of `fl`. -/
def passed (Ks fl : List Nat) (l : List (Nat × Nat)) : Bool := Ks.all (fun p => !fl.any (Nat.beq p)) && l.all fun (a, b) => (List.range (b - a)).all fun j =>
  Nat.blt 0 (a + j) && (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all fun p => Ks.any (Nat.beq p) || (within l p && !fl.any (Nat.beq p))

namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

/-- **From the lines `F` back to them only by the end of a turn.** -/
theorem once_turn {fl F : List Nat} {S : List (Nat × Nat)} (ok : onceIn fl F S = true) (hij : i < j) (hj : j < rs.length) (hp : (st i).pc ∈ F) (hq : (st j).pc ∈ F) : turns st fl i < turns st fl j := by
  unfold onceIn at ok
  rw [Bool.and_eq_true] at ok
  have hF : ∀ p ∈ F, within S p = false ∧ ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h => by
    have := List.all_eq_true.1 ok.1 p h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.2, List.all_eq_true.1 this.2⟩
  have hS : ∀ p, within S p = true → fl.any (Nat.beq p) = false → ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h hne => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ h1) (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega, hne, Bool.false_or] at this
    exact List.all_eq_true.1 this
  have key : ∀ n, i + 1 + n ≤ j → within S (st (i + 1 + n)).pc = true ∨ turns st fl i < turns st fl (i + 1 + n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rcases T.goes (i := i) (by omega) with h | ⟨h, -⟩
      · exact (T.goes_len (i := i + 1) (by omega) h).elim
      · exact .inl ((hF _ hp).2 _ h)
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · cases hK : fl.any (Nat.beq (st (i + 1 + n)).pc) with
        | true =>
          right
          have h1 := turns_mono (st := st) (fl := fl) (show i ≤ i + 1 + n by omega)
          change _ < turns st fl (i + 1 + n + 1)
          rw [turns_succ, hK]; simp only [Bool.cond_true]; omega
        | false =>
          rcases T.goes (i := i + 1 + n) (by omega) with h2 | ⟨h2, -⟩
          · exact (T.goes_len (i := i + 1 + n + 1) (by omega) h2).elim
          · exact .inl (hS _ h hK _ h2)
      · exact .inr (h.trans_le (turns_mono (by omega)))
  have h1 := key (j - (i + 1)) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at h1
  exact h1.resolve_left fun h => by rw [(hF _ hq).1] at h; cases h

theorem once_turn_eq {fl F : List Nat} {S : List (Nat × Nat)} (ok : onceIn fl F S = true) (hi : i < rs.length) (hj : j < rs.length) (hp : (st i).pc ∈ F) (hq : (st j).pc ∈ F) (h : turns st fl i = turns st fl j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := T.once_turn ok h1 hj hp hq; omega
  · exact h1
  · have := T.once_turn ok h1 hi hq hp; omega

/-- **Behind the lines `Ks`, in the same turn.** -/
theorem behind_turn {Ks fl : List Nat} {l : List (Nat × Nat)} (ok : passed Ks fl l = true) : ∀ {i}, i ≤ rs.length → within l (st i).pc = true → (st i).pc < tlen → ∃ j < i, Ks.any (Nat.beq (st j).pc) = true ∧ turns st fl j = turns st fl i ∧ ∀ m, j < m → m ≤ i → within l (st m).pc = true := by
  unfold passed at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨ok0, ok⟩ := ok
  intro i
  induction i with
  | zero =>
    intro _ h hl
    exfalso
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) ((st 0).pc - a) (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
    have h3 := T.pc0; have := T.code.cases; unfold tlen at hl; omega
  | succ i ih =>
    intro hi h hl
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) ((st (i + 1)).pc - a) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, show a + ((st (i + 1)).pc - a) = (st (i + 1)).pc by omega, blt_dec, decide_eq_true_eq] at this
    obtain ⟨hsk, hm⟩ := T.came (i := i) (by omega) hl (by omega)
    have h3 := List.all_eq_true.1 this.2 _ hm
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h3
    rcases h3 with h3 | ⟨h3, h4⟩
    · obtain ⟨p, h5, h6⟩ := List.any_eq_true.1 h3
      rw [Nat.beq_eq] at h6
      have h7 := List.all_eq_true.1 ok0 _ h5
      rw [← h6, Bool.not_eq_true'] at h7
      exact ⟨i, by omega, h3, by rw [turns_succ, h7]; rfl, fun m h8 h9 => by rw [show m = i + 1 by omega]; exact h⟩
    · obtain ⟨j, h5, h6, h7, h8⟩ := ih (by omega) h3 (T.lt_text hsk (by omega))
      refine ⟨j, by omega, h6, by rw [turns_succ, h4, h7]; rfl, fun m h9 h10 => ?_⟩
      by_cases h11 : m = i + 1
      · rw [h11]; exact h
      · exact h8 m h9 (by omega)
end Way

/-- The lines where the scheduler waits for a free slot. -/
def schedWaits : List Nat := [1137, 2639, 2791, 3132]
/-- What lies behind such a wait in its turn, and behind the last one the end marks. -/
theorem waits_behind : passed schedWaits schedTurns [(1138, 1211), (2626, 2633), (2640, 2784), (2792, 3126), (3133, 3245)] = true := by decide +kernel

variable {k : Job} {C : Calls} (W : World k C)
namespace World
/-- How many turns a lane of the scheduler has ended. -/
abbrev tn (t : Thread k) (i : Nat) : Nat := turns (W.st t) schedTurns i
variable {W}

/-- **A turn's wait**, before the thread goes on in it. -/
theorem waited {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hl : W.pc t i < tlen) (h : within [(1138, 1211), (2626, 2633), (2640, 2784), (2792, 3126), (3133, 3245)] (W.pc t i) = true) : ∃ j < i, W.pc t j ∈ schedWaits ∧ W.tn t j = W.tn t i := by
  obtain ⟨j, h1, h2, h3, -⟩ := (W.way t).behind_turn waits_behind hi h hl
  obtain ⟨p, h4, h5⟩ := List.any_eq_true.1 h2
  rw [Nat.beq_eq] at h5
  exact ⟨j, h1, by rw [show W.pc t j = p from h5]; exact h4, h3⟩

/-- **The scheduler's `n`-th wait**, for a lane that has ended more turns. -/
theorem waited_nth {t : Thread k} {i n : Nat} (hi : i ≤ (W.runs t).length) (h : n < W.tn t i) : ∃ j < i, W.pc t j ∈ schedWaits ∧ W.tn t j = n := by
  obtain ⟨j, h1, h2, h3⟩ := turns_nth h
  obtain ⟨p, h4, h5⟩ := List.any_eq_true.1 h2
  rw [Nat.beq_eq] at h5
  have h6 : within [(1138, 1211), (2626, 2633), (2640, 2784), (2792, 3126), (3133, 3245)] p = true ∧ p < tlen := by
    simp only [schedTurns, List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m, h7, h8, h9⟩ := waited (W := W) (t := t) (i := j) (by omega) (by rw [show W.pc t j = p from h5]; exact h6.2) (by rw [show W.pc t j = p from h5]; exact h6.1)
  exact ⟨m, by omega, h8, h9.trans h3⟩

/-- **The slot and the phase of a turn.** -/
theorem sched_pair {t : Thread k} {i a b : Nat} (hi : i ≤ (W.runs t).length) {p : Nat} (hpc : W.pc t i = p) (hl : p < tlen) (h : schedPair p = some (a, b)) (ha : a ≠ 0) : W.ρ t i a = W.tn t i % 2 ∧ W.ρ t i b = W.tn t i / 2 % 2 := by
  subst hpc
  exact ((W.way t).pairs sched_ok hi hl h |>.resolve_left fun h => ha h.1).2
end World
end Lachesis.MegaMoeEightGpus
