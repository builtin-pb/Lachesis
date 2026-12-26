import Front.Prog
/-! # Registers' numbers from a finished table -/
namespace Lachesis.Shape
open Front

/-- The registers numbered once `m` are: the first `m` entries of the table `r`. -/
def upTo (r : Nat → Option Nat) (m : Nat) : List (Option Nat) := (List.range m).map r

/-- `r` names no id twice below `N`: a bit for each id seen. -/
def onceBelow (r : Nat → Option Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, i, seen => match r i with
    | none => onceBelow r n (i + 1) seen
    | some x => !Nat.testBit seen x && onceBelow r n (i + 1) (seen ||| 1 <<< x)

theorem once_ne {r : Nat → Option Nat} : ∀ {n i seen}, onceBelow r n i seen = true →
    (∀ j x, i ≤ j → j < i + n → r j = some x → seen.testBit x = false) ∧
    ∀ j j' x, i ≤ j → j < j' → j' < i + n → r j = some x → r j' ≠ some x := by
  intro n
  induction n with
  | zero => intro i seen _; exact ⟨fun j x h h' => absurd h' (by omega), fun j j' x h h' h'' => absurd h'' (by omega)⟩
  | succ n ih =>
    intro i seen h
    rw [onceBelow] at h
    cases e : r i with
    | none =>
      rw [e] at h
      have ⟨a, b⟩ := ih h
      refine ⟨fun j x h1 h2 h3 => ?_, fun j j' x h1 h2 h3 h4 => ?_⟩
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [e] at h3; cases h3
        · exact a j x h1 (by omega) h3
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [e] at h4; cases h4
        · exact b j j' x h1 h2 (by omega) h4
    | some y =>
      rw [e] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h0, h⟩ := h
      have ⟨a, b⟩ := ih h
      have a' : ∀ j x, i + 1 ≤ j → j < i + 1 + n → r j = some x → seen.testBit x = false ∧ x ≠ y := by
        intro j x h1 h2 h3
        have := a j x h1 h2 h3
        simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_shiftLeft] at this
        refine ⟨this.1, ?_⟩
        rintro rfl
        simp at this
      refine ⟨fun j x h1 h2 h3 => ?_, fun j j' x h1 h2 h3 h4 => ?_⟩
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [e] at h3; cases h3; exact h0
        · exact (a' j x h1 (by omega) h3).1
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [e] at h4; cases h4
          exact fun h5 => (a' j' _ h2 (by omega) h5).2 rfl
        · exact b j j' x h1 h2 (by omega) h4

/-- The table `r` of `N` registers. -/
structure Table (r : Nat → Option Nat) (N : Nat) : Prop where
  once : onceBelow r N 0 0 = true

theorem idxOf_upTo {r : Nat → Option Nat} {N k x : Nat} (h : Table r N) (hk : k < N) (e : r k = some x) (m : Nat) (hm : m ≤ N) :
    (upTo r m).idxOf (some x) = min k m := by
  induction m with
  | zero => simp [upTo]
  | succ m ih =>
    have ih := ih (by omega)
    have s : upTo r (m + 1) = upTo r m ++ [r m] := by simp [upTo, List.range_succ]
    have l : (upTo r m).length = m := by simp [upTo]
    rw [s, List.idxOf_append]
    split
    · rename_i hm'
      have := List.idxOf_lt_length_of_mem hm'
      omega
    · rename_i hm'
      have : m ≤ k := by
        have := List.idxOf_eq_length hm'
        omega
      rcases Nat.eq_or_lt_of_le this with rfl | lt
      · simp [e, l]
      · have : r m ≠ some x := fun h' => (once_ne h.once).2 m k x (by omega) lt (by omega) h' e
        rw [List.idxOf_cons_ne _ this]; simp [l]; omega

variable {r : Nat → Option Nat} {N : Nat} {w : Warned}

private theorem regOf_run (x : Nat) (rs : List (Option Nat)) (w : Warned) :
    regOf x ⟨rs, w⟩ = .ok (rs.idxOf (some x), ⟨if rs.idxOf (some x) == rs.length then rs ++ [some x] else rs, w⟩) := by
  unfold regOf
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure]
  split <;> rfl

private theorem length_upTo (m : Nat) : (upTo r m).length = m := by simp [upTo]

private theorem upTo_succ (m : Nat) : upTo r (m + 1) = upTo r m ++ [r m] := by simp [upTo, List.range_succ]

theorem regOf_old {k x m} (h : Table r N) (e : r k = some x) (hk : Nat.ble (k + 1) m = true) (hm : Nat.ble m N = true) :
    regOf x ⟨upTo r m, w⟩ = .ok (k, ⟨upTo r m, w⟩) := by
  have hk := Nat.le_of_ble_eq_true hk; have hm := Nat.le_of_ble_eq_true hm
  rw [regOf_run, idxOf_upTo h (by omega) e m hm, length_upTo, Nat.min_eq_left (by omega), beq_eq_false_iff_ne.2 (by omega)]
  rfl

theorem regOf_new {k x} (h : Table r N) (e : r k = some x) (hm : Nat.ble (k + 1) N = true) :
    regOf x ⟨upTo r k, w⟩ = .ok (k, ⟨upTo r (k + 1), w⟩) := by
  have hm := Nat.le_of_ble_eq_true hm
  rw [regOf_run, idxOf_upTo h (by omega) e k (by omega), length_upTo, Nat.min_self, upTo_succ, e]
  simp

theorem fresh_new {k} (e : r k = none) : freshReg ⟨upTo r k, w⟩ = .ok (k, ⟨upTo r (k + 1), w⟩) := by
  rw [upTo_succ, e]
  show Except.ok ((upTo r k).length, _) = _
  rw [length_upTo]

end Lachesis.Shape
