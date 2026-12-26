import Kernels.MegaMoeEightGpus.Roles

/-!
# How often a thread has been where

`Pot δ w`: a table `δ` of the text's lines says how far the visits, weighed by `w`, stand wherever a thread is at a line that has an entry. The check is of the lines that have one. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

/-- The weighed visits. -/
def weigh (st : Nat → State) (w : List (Nat × Int)) (i : Nat) : Int := (w.map fun (K, a) => a * (cnt st K i : Int)).sum

def wt (w : List (Nat × Int)) (p : Nat) : Int := match w with
  | [] => 0
  | (K, a) :: w => bif Nat.beq K p then a + wt w p else wt w p

/-- An entry fits the entries of the lines before it; the weighed lines are the text's. -/
def potOk (δ : Nat → Option Int) (w : List (Nat × Int)) (q : Nat) : Bool := match δ q with
  | none => true
  | some b => bif Nat.beq q 0 then decide (b = 0) && w.all (fun (K, _) => Nat.blt K tlen) else (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => match δ p with
    | some a => decide (b = a + wt w p)
    | none => false

/-- `δ`'s lines lie in these ranges. -/
def within (l : List (Nat × Nat)) (q : Nat) : Bool := l.any fun (a, b) => Nat.ble a q && Nat.blt q b

theorem weigh_succ (st : Nat → State) (i : Nat) : ∀ w : List (Nat × Int), weigh st w (i + 1) = weigh st w i + wt w (st i).pc
  | [] => rfl
  | (K, a) :: w => by
    have := weigh_succ st i w
    simp only [weigh, List.map_cons, List.sum_cons, wt, cnt, beq_dec] at this ⊢
    rw [this]
    by_cases h : (st i).pc = K
    · subst h; simp only [ite_true, decide_true, Bool.cond_true]; push_cast; ring
    · simp only [h, ite_false, show decide (K = (st i).pc) = false by simpa using Ne.symm h, Bool.cond_false]; push_cast; ring

theorem zero_weigh {st : Nat → State} {i : Nat} : ∀ {w : List (Nat × Int)}, (∀ K ∈ w.map (·.1), cnt st K i = 0) → weigh st w i = 0
  | [], _ => rfl
  | (K, a) :: w, h => by
    have := zero_weigh (st := st) (i := i) (w := w) fun K hK => h K (.tail _ hK)
    unfold weigh at this ⊢
    rw [List.map_cons, List.sum_cons, this]; show a * (cnt st K i : Int) + 0 = 0; rw [h K (.head _)]; simp

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

/-- The text's lines have not been run before line 0. -/
theorem cnt_skip {K : Nat} (hK : K < tlen) {i : Nat} (h : i ≤ skip e) (hi : i ≤ rs.length) : cnt st K i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [cnt]
    rw [ih (by omega) (by omega), ite_eq_right (by have := (T.before (i := i) (by omega) (by omega)).1; unfold tlen at hK; omega)]

/-- How a thread came to a line of the text other than the first. -/
theorem came (hi : i < rs.length) (hl : (st (i + 1)).pc < tlen) (h0 : (st (i + 1)).pc ≠ 0) : skip e ≤ i ∧ (st i).pc ∈ (match cutOf (st (i + 1)).pc with | some _ => predT (st (i + 1)).pc | none => [(st (i + 1)).pc - 1]) := by
  have hs : skip e ≤ i := by
    have := T.skip_le (i := i + 1) (by omega) hl
    by_contra h
    exact h0 (by rw [show i + 1 = skip e by omega]; exact T.at_skip (by omega))
  refine ⟨hs, ?_⟩
  rcases T.goes hi with h2 | ⟨h2, h3⟩
  · have := T.code.cases; unfold tlen at hl; omega
  · cases hc : cutOf (st (i + 1)).pc with
    | some B => exact predT_ok (T.lt_text hs hi) h2 (by rw [hc]; rfl)
    | none => simp only [List.mem_singleton]; have := h3 hc; omega

theorem pot {δ : Nat → Option Int} {w : List (Nat × Int)} (ok : ∀ q < tlen, potOk δ w q = true) : ∀ {i}, i ≤ rs.length → ∀ {a}, (st i).pc < tlen → δ (st i).pc = some a → weigh st w i = a := by
  intro i
  induction i with
  | zero =>
    intro hi a hl h
    have hp : (st 0).pc = 0 := by have := T.pc0; have := T.code.cases; unfold tlen at hl; omega
    have := ok _ hl
    unfold potOk at this
    rw [h, hp] at this
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1]; exact zero_weigh fun K _ => rfl
  | succ i ih =>
    intro hi a hl h
    have h1 := ok _ hl
    unfold potOk at h1
    rw [h] at h1
    simp only at h1
    cases h0 : Nat.beq (st (i + 1)).pc 0 with
    | true =>
      rw [h0, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [h1.1]
      rw [Nat.beq_eq] at h0
      have hs : skip e = i + 1 := by
        have h3 := T.skip_le hi hl
        by_contra h4
        rcases T.goes (i := i) (by omega) with h2 | ⟨h2, -⟩
        · have := T.code.cases; omega
        · have := predT_ok (T.lt_text (i := i) (by omega) (by omega)) h2 (by rw [h0]; rfl)
          rw [h0] at this; exact absurd this (by rw [show predT 0 = [] by decide +kernel]; simp)
      refine zero_weigh fun K hK => T.cnt_skip ?_ hs.ge hi
      obtain ⟨⟨K, b⟩, h5, rfl⟩ := List.mem_map.1 hK
      simpa [blt_dec] using List.all_eq_true.1 h1.2 _ h5
    | false =>
      have hp := (T.came (i := i) (by omega) hl (fun h => by rw [h] at h0; cases h0))
      rw [h0, Bool.cond_false, List.all_eq_true] at h1
      have h4 := h1 _ hp.2
      split at h4
      · rename_i b hb
        rw [decide_eq_true_eq] at h4
        rw [weigh_succ, ih (by omega) (T.lt_text hp.1 (by omega)) hb, h4]
      · cases h4
end Way

/-- A table's check, on its lines only. -/
theorem pot_ok {δ : Nat → Option Int} {w : List (Nat × Int)} (l : List (Nat × Nat)) (h0 : ∀ q, within l q = false → δ q = none) (h : (l.all fun (a, b) => (List.range (b - a)).all fun j => potOk δ w (a + j)) = true) : ∀ q < tlen, potOk δ w q = true := by
  intro q _
  cases hw : within l q with
  | false => unfold potOk; rw [h0 q hw]
  | true =>
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 hw
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 h _ h1) (q - a) (List.mem_range.2 (by omega))
    rwa [show a + (q - a) = q by omega] at this

/-- A table given by ranges. -/
def tab (l : List (Nat × Nat × Int)) (q : Nat) : Option Int := match l with
  | [] => none
  | (a, b, x) :: l => bif Nat.ble a q && Nat.blt q b then some x else tab l q

theorem tab_out : ∀ (l : List (Nat × Nat × Int)) (q : Nat), within (l.map fun (a, b, _) => (a, b)) q = false → tab l q = none
  | [], _, _ => rfl
  | (a, b, x) :: l, q, h => by
    simp only [List.map_cons, within, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [tab, h.1, Bool.cond_false]
    exact tab_out l q h.2

theorem tab_ok {l : List (Nat × Nat × Int)} {w : List (Nat × Int)} (h : ((l.map fun (a, b, _) => (a, b)).all fun (a, b) => (List.range (b - a)).all fun j => potOk (tab l) w (a + j)) = true) : ∀ q < tlen, potOk (tab l) w q = true :=
  pot_ok _ (tab_out l) h

/-- Every way to these lines passes line `H`. -/
def domOk (H : Nat) (l : List (Nat × Nat)) : Bool := l.all fun (a, b) => (List.range (b - a)).all fun j =>
  Nat.blt 0 (a + j) && (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all fun p => Nat.beq p H || within l p

namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

theorem dom {H : Nat} {l : List (Nat × Nat)} (ok : domOk H l = true) : ∀ {i}, i ≤ rs.length → within l (st i).pc = true → (st i).pc < tlen → 0 < cnt st H i := by
  have key : ∀ q, within l q = true → 0 < q ∧ ∀ p ∈ (match cutOf q with | some _ => predT q | none => [q - 1]), p = H ∨ within l p = true := fun q h => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) (q - a) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, show a + (q - a) = q by omega, blt_dec, decide_eq_true_eq] at this
    exact ⟨this.1, fun p hp => by simpa [beq_dec] using List.all_eq_true.1 this.2 p hp⟩
  intro i
  induction i with
  | zero =>
    intro _ h hl
    have h1 := (key _ h).1
    have := T.pc0; have := T.code.cases; unfold tlen at hl; omega
  | succ i ih =>
    intro hi h hl
    obtain ⟨h1, h2⟩ := key _ h
    obtain ⟨hs, hp⟩ := T.came (i := i) (by omega) hl (by omega)
    simp only [cnt]
    rcases h2 _ hp with h3 | h3
    · rw [ite_eq_left h3]; omega
    · have := ih (by omega) h3 (T.lt_text hs (by omega)); omega

theorem last_visit {K : Nat} : ∀ {i n : Nat}, cnt st K i = n + 1 → ∃ j < i, (st j).pc = K ∧ cnt st K j = n ∧ ∀ m, j < m → m < i → (st m).pc ≠ K
  | 0, n, h => by cases h
  | i + 1, n, h => by
    simp only [cnt] at h
    by_cases h1 : (st i).pc = K
    · rw [ite_eq_left h1] at h
      exact ⟨i, by omega, h1, by omega, fun m _ _ => by omega⟩
    · rw [ite_eq_right h1] at h
      obtain ⟨j, h2, h3, h4, h5⟩ := last_visit (i := i) (n := n) h
      exact ⟨j, by omega, h3, h4, fun m h6 h7 => by
        by_cases h8 : m = i
        · exact h8 ▸ h1
        · exact h5 m h6 (by omega)⟩

theorem cnt_mono {K : Nat} (h : i ≤ j) : cnt st K i ≤ cnt st K j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · have := ih (by omega); simp only [cnt]; omega

/-- The end has no numbers of its own. -/
theorem ownBy_end {v : Nat} (h : (st i).pc = e.code.length) : ownBy (st i).pc v = false := by
  unfold ownBy; split
  · rename_i B hB; rw [h] at hB; exact owns_end T.code hB v
  · rfl

/-- The least of the blocks' own numbers. -/
theorem owned {q v : Nat} (h : ownBy q v = true) (hq : q < len) : 100000 ≤ v := by
  unfold ownBy at h; split at h
  · rename_i B hB
    have hc := (cut_all (head_ok hq hB).2).1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq, owns, blt_dec] at h; omega
  · cases h

/-- A block's own number stays until the thread comes to the block again. -/
theorem hold {H v : Nat} (hv : ∀ q < len, ownBy q v = true → q = H) (hv' : 100000 ≤ v) (hij : i ≤ j) (hj : j ≤ rs.length) (h : ∀ m, i < m → m ≤ j → (st m).pc ≠ H) : ρ j v = ρ i v := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · rw [T.keep (by omega) (by have := T.pc_lt (i := j) (by omega); unfold ans; unfold len at this; omega) ?_, ih (by omega) (by omega) fun m h2 h3 => h m h2 (by omega)]
      by_contra h2
      have h2 : ownBy (st (j + 1)).pc v = true := by simpa using h2
      rcases T.goes (i := j) (by omega) with h4 | ⟨h4, -⟩
      · rw [T.ownBy_end h4] at h2; cases h2
      · exact h (j + 1) (by omega) (le_refl _) (hv _ ((T.nx (by omega : j < rs.length)).on.1.next h4).2.1 h2)

/-- What a line gave stays until the thread is there again. -/
theorem hold_ans {K k : Nat} (hk : k < 8) (hK : K < len) (hij : i ≤ j) (hj : j ≤ rs.length) (h : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : ρ j (ans K k) = ρ i (ans K k) := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h1 : i = j + 1
    · rw [h1]
    · rw [T.keep (by omega) (by have := h j (by omega) (by omega); unfold ans; omega) ?_, ih (by omega) (by omega) fun m h2 h3 => h m h2 (by omega)]
      by_contra h2
      have h2 : ownBy (st (j + 1)).pc (ans K k) = true := by simpa using h2
      rcases T.goes (i := j) (by omega) with h4 | ⟨h4, -⟩
      · rw [T.ownBy_end h4] at h2; cases h2
      · have := T.owned h2 ((T.nx (by omega : j < rs.length)).on.1.next h4).2.1
        unfold ans at this; unfold len at hK; omega
end Way

end Lachesis.MegaMoeEightGpus
