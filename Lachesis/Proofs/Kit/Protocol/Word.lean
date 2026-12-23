import Proofs.Kit.Phase

/-!
# Phases with mixed arrivals

A phase has one seat for each unit of participation. In a transfer, one seat
owns the expect and each other seat one completion. The invariant describes
the word after *any subset* of a phase, including completions that precede
the expect in coherence. `step` checks the invariant against `Upd.eval`.
-/

namespace Lachesis.Exec.Protocol

inductive Mode
  | mb (count : Nat)
  | transfer (parts bytes : Nat)
  | bar (k n : Nat)
  deriving DecidableEq, Repr

namespace Mode

def slots : Mode → Nat
  | .mb c | .bar _ c => c
  | .transfer k _ => k + 1

def Valid : Mode → Prop
  | .mb c | .bar _ c => 0 < c
  | .transfer k b => 0 < b ∧ k * b < 2 ^ 20

theorem valid_slots {d : Mode} (h : d.Valid) : 0 < d.slots := by
  cases d with
  | transfer => exact Nat.succ_pos _
  | _ => exact h

def upd : Mode → Nat → Upd
  | .mb _, _ => .mb 1 0
  | .transfer k b, 0 => .mb 1 (k*b)
  | .transfer _ b, _ + 1 => .mb 0 (- (b : Int))
  | .bar k n, _ => .bar (k, none) 0 n 1

private def debt (k b : Nat) (S : Finset Nat) : Int :=
  ((if 0 ∈ S then (↑k : Int) + 1 else 0) - S.card) * b

def state (d : Mode) (m : Nat) (S : Finset Nat) : Val :=
  match d with
  | .mb c => .mbar ⟨c, m, c - S.card, 0⟩
  | .transfer k b => .mbar ⟨1, m, if 0 ∈ S then 0 else 1, debt k b S⟩
  | .bar k _ => .bar ⟨List.replicate (m) 0, S.card, (if S.card = 0 then 0 else k, none), 0⟩

@[simp] theorem state_obj (d : Mode) (m S) : (d.state m S).obj = true := by cases d <;> rfl
@[simp] theorem state_phase (d : Mode) (m S) : (d.state m S).phase = m := by
  cases d <;> first | rfl | simp [state, Val.phase, BarState.phase]
@[simp] theorem upd_obj (d : Mode) (p) : (d.upd p).obj = true := by cases d <;> cases p <;> rfl

private theorem debt_step {k b p : Nat} {S : Finset Nat}
    (hn : p ∉ S) :
    debt k b S + (if p = 0 then (k : Int) * b else - (b : Int)) =
      debt k b (insert p S) := by
  unfold debt
  rw [Finset.card_insert_of_notMem hn]
  by_cases h : p = 0
  · subst p
    simp only [hn, Finset.mem_insert_self, ite_true, ite_false, Int.natCast_add, Int.natCast_one]
    rw [← Int.add_mul]
    congr 1
    omega
  · rw [ite_eq_right h, ← neg_one_mul (↑b : Int), ← Int.add_mul]
    simp only [Finset.mem_insert, Ne.symm h, false_or, Int.natCast_add, Int.natCast_one]
    congr 1
    omega

private theorem debt_ok {k b : Nat} {S : Finset Nat}
    (h : k*b < 2^20) (hs : S ⊆ Finset.range (k+1)) :
    MbState.txOk (debt k b S) = true := by
  rw [MbState.txOk, decide_eq_true_eq, debt, Int.natAbs_mul, Int.natAbs_natCast]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right b _) h
  split
  · have : 0 < S.card := Finset.card_pos.mpr ⟨0, by assumption⟩
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    omega
  · have : S ⊂ Finset.range (k+1) :=
      ⟨hs, fun h' => by exact (show 0 ∉ S by assumption) (h' (by simp))⟩
    have := Finset.card_lt_card this
    rw [Finset.card_range] at this
    omega

private theorem transfer_step {k b p : Nat} {S : Finset Nat}
    (hv : (transfer k b).Valid) (hp : p < k + 1)
    (hn : p ∉ S) (hs : S ⊆ Finset.range (k+1)) (m : Nat) :
    ((transfer k b).upd p).eval ((transfer k b).state m S) =
      some (if (insert p S).card = k + 1 then (transfer k b).state (m+1) ∅
        else (transfer k b).state m (insert p S)) := by
  obtain ⟨hb, hk⟩ := hv
  let T := insert p S
  have hT : T ⊆ Finset.range (k+1) := Finset.insert_subset (Finset.mem_range.mpr hp) hs
  let x : Int := if p = 0 then (k : Int) * b else - (b : Int)
  have hx : MbState.txOk x = true := by
    simp only [x, MbState.txOk, decide_eq_true_eq]
    split
    · simpa [Int.natAbs_mul]
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      have := Nat.mul_le_mul_right b (show 1 ≤ k by omega)
      omega
  have hx' : debt k b S + x = debt k b T := debt_step hn
  have hu : (transfer k b).upd p = .mb (if p = 0 then 1 else 0) x := by
    cases p <;> simp [upd, x]
  have hi : (if p = 0 then 1 else 0) ≤ (if 0 ∈ S then 0 else 1) := by
    split <;> split <;> first | omega | grind
  have hpending : (if 0 ∈ S then 0 else 1) - (if p = 0 then 1 else 0) =
      (if 0 ∈ T then 0 else 1 : Nat) := by simp only [T, Finset.mem_insert]; grind
  have hdone : (((if 0 ∈ T then 0 else 1 : Nat) == 0) && debt k b T == 0) =
      decide (T.card = k + 1) := by
    apply Bool.eq_iff_iff.mpr
    by_cases h : 0 ∈ T
    · simp [h, debt, hb.ne']; omega
    · have : T ⊂ Finset.range (k+1) := ⟨hT, fun h' => h (h' (by simp))⟩
      have := Finset.card_lt_card this
      rw [Finset.card_range] at this
      simp [h, this.ne]
  have hc : debt k b S ≤ 0 ∨ 0 ≤ debt k b T ∨ (if p = 0 then 1 else 0) < (if 0 ∈ S then 0 else 1 : Nat) := by
    have := Finset.card_le_card hT
    rw [Finset.card_range] at this
    by_cases h0 : 0 ∈ T
    · exact .inr (.inl (by unfold debt; rw [if_pos h0]; exact mul_nonneg (by omega) (by positivity)))
    · have h0' : 0 ∉ S := fun h => h0 (Finset.mem_insert_of_mem h)
      exact .inl (by unfold debt; rw [if_neg h0']; exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
  simp only [hu, state, Upd.eval, Upd.mbStep, hi, hx, hx', debt_ok hk hT, hc, and_self, ite_true,
    MbState.step, hpending, hdone, decide_eq_true_eq]
  split <;> simp [debt, T]

theorem step {d : Mode} {S : Finset Nat} {p : Nat} (hv : d.Valid)
    (hs : S ⊆ Finset.range d.slots) (hp : p < d.slots) (hn : p ∉ S) (m : Nat) :
    (d.upd p).eval (d.state m S) =
      some (if (insert p S).card = d.slots then d.state (m+1) ∅ else d.state m (insert p S)) := by
  have hlt := Finset.card_lt_card (show S ⊂ Finset.range d.slots from
    ⟨hs, fun h => hn (h (Finset.mem_range.mpr hp))⟩)
  rw [Finset.card_range] at hlt
  cases d with
  | transfer => exact transfer_step hv hp hn hs m
  | mb c =>
    change S.card < c at hlt
    have : 1 ≤ c - S.card := by omega
    simp only [slots, upd, state, Upd.eval, Upd.mbStep, this, MbState.txOk, MbState.step,
      Finset.card_insert_of_notMem hn, Finset.card_empty]
    simp [Nat.sub_sub]
    split <;> split <;> first | omega | rfl
  | bar k n =>
    change S.card < n at hlt
    have : S.card = 0 ∨ ((if S.card = 0 then 0 else k), (none : Option AluOp)) = (k, none) := by split <;> simp [*]
    simp only [slots, upd, state, Upd.eval, BarState.arrive, this, ite_true, Finset.card_insert_of_notMem hn]
    simp [List.replicate_succ']
    split <;> split <;> first | omega | rfl

end Mode
end Lachesis.Exec.Protocol
