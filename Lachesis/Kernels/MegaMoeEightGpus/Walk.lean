import Kernels.MegaMoeEightGpus.Preds

/-!
# Following a thread between the heads of blocks

A thread of a launch that comes after others begins with two lines behind the text (`skip`), then comes to line 0, and is in the text from there on (`Way.in_text`). Between two heads it goes line by line (`Way.stretch`). Entering a head, it takes the block's own numbers from the registers it comes with (`edge`), and all others stay (`Way.keep`). So what holds at the heads is proved edge by edge (`Way.heads`), whatever the thread is told. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The last head up to a line. -/
def headOf : Nat → Nat
  | 0 => 0
  | p + 1 => match cutOf (p + 1) with | some _ => p + 1 | none => headOf p

theorem headOf_le : ∀ p, headOf p ≤ p
  | 0 => le_refl _
  | p + 1 => by unfold headOf; split <;> [exact le_refl _; exact (headOf_le p).trans (Nat.le_succ p)]

theorem headOf_cut : ∀ p, (cutOf (headOf p)).isSome := by
  intro p
  induction p with
  | zero => decide +kernel
  | succ p ih => unfold headOf; split <;> [(rename_i B hB; rw [hB]; rfl); exact ih]

/-- The registers of line `p`'s bank, with those that may be unset. -/
def allAt (p : Nat) : Bk := evolve p (bankAt p) ++ (mayAt p).map fun (x, t, _) => (x, t)

/-- What a block's own numbers become on the way from line `p` to its head `q`. -/
def edge (p q : Nat) : List (Nat × Option Term) := match cutOf q with
  | some B => B.all.filterMap fun (x, t) => match t with
    | .var v => bif owns B v then some (v, look (allAt p) x) else none
    | _ => none
  | none => []

def ownBy (q v : Nat) : Bool := match cutOf q with | some B => owns B v | none => false

/-- How many lines a thread runs before the text's first. -/
def skip (e : Env Nat Loc) : Nat := if e.entry = 0 then 0 else 2

section
variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

/-- A thread's tape with what every use of it needs. -/
structure Way (e : Env Nat Loc) (rs : List Rec) (z : State) (st : Nat → State) (ρ : Nat → Valuation) : Prop extends Tape e rs z st ρ where
  code : Text e
  small : e.window < 2 ^ 32

namespace Way
variable (T : Way e rs z st ρ) {i p q v : Nat}
include T

theorem nx (hi : i < rs.length) : Nx e (ρ i) (st i) rs[i] (st (i + 1)) := T.toTape.nx T.code T.small (List.getElem?_eq_getElem hi)
theorem nx' {r : Rec} (hi : rs[i]? = some r) : Nx e (ρ i) (st i) r (st (i + 1)) := T.toTape.nx T.code T.small hi
theorem pc0 : (st 0).pc = e.entry := by rw [T.start.1]; rfl
theorem pc_lt (hi : i < rs.length) : (st i).pc < len := (T.nx hi).lt
theorem pc_in (hi : i < rs.length) : (st i).pc < e.code.length := (T.nx hi).in_code

theorem goes (hi : i < rs.length) : (st (i + 1)).pc = e.code.length ∨ (st (i + 1)).pc ∈ Warp.succs (st i).pc (line (st i).pc).1 (line (st i).pc).2 ∧ (cutOf (st (i + 1)).pc = none → (st (i + 1)).pc = (st i).pc + 1) := by
  have N := T.nx hi
  rcases N.to with h | h
  · right
    refine ⟨h, fun hn => ?_⟩
    rcases (N.on.1.next h).2.2 with ⟨B, hB, -⟩ | ⟨-, h⟩
    · rw [hB] at hn; cases hn
    · exact h
  · exact .inl h

/-- A launch that waits for none begins at line 0; the others two lines before. -/
theorem before (h : i < skip e) (hi : i ≤ rs.length) : (st i).pc = 6503 + i ∧ e.code.length = 6505 := by
  unfold skip at h
  split at h
  · omega
  · rename_i h0
    obtain ⟨h1, h2⟩ := T.code.cases.resolve_left (fun h => h0 h.2)
    refine ⟨?_, h1⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [T.pc0, h2]
    · have h3 : (st 0).pc = 6503 := by rw [T.pc0, h2]
      have := (T.nx (i := 0) (by omega)).straight (g := none) (i := .asyncWait .start) (by rw [h3]; exact line_wait) rfl (.inl rfl)
      rw [this, h3]

/-- **It comes to line 0**. -/
theorem at_skip (h : skip e ≤ rs.length) : (st (skip e)).pc = 0 := by
  by_cases h0 : e.entry = 0
  · have : skip e = 0 := by simp [skip, h0]
    rw [this, T.pc0, h0]
  · have h2 : skip e = 2 := by simp [skip, h0]
    rw [h2] at h ⊢
    have h3 := (T.before (i := 1) (by omega) (by omega)).1
    exact ((T.nx (i := 1) (by omega)).goes (q := 0) (by rw [h3]; exact line_start)).1

/-- **From there on it is in the text**, or at its end. -/
theorem in_text : ∀ {i}, skip e ≤ i → i ≤ rs.length → (st i).pc < tlen ∨ (st i).pc = e.code.length := by
  intro i h hi
  induction i with
  | zero => left; rw [show 0 = skip e by omega, T.at_skip (by omega)]; decide
  | succ i ih =>
    by_cases h1 : skip e = i + 1
    · left; rw [← h1, T.at_skip (by omega)]; decide
    · have h2 := (ih (by omega) (by omega)).resolve_right (by have := T.pc_in (i := i) (by omega); omega)
      rcases T.goes (i := i) (by omega) with h3 | ⟨h3, -⟩
      · exact .inr h3
      · left; simpa [blt_dec] using List.all_eq_true.1 (List.all_eq_true.1 succs_in _ (List.mem_range.2 h2)) _ h3

/-- A line that a thread runs from there on is the text's. -/
theorem lt_text (h : skip e ≤ i) (hi : i < rs.length) : (st i).pc < tlen := (T.in_text h hi.le).resolve_right (by have := T.pc_in hi; omega)

/-- At a line of the text it is in the text. -/
theorem skip_le (hi : i ≤ rs.length) (h : (st i).pc < tlen) : skip e ≤ i := by
  by_contra h1
  have := (T.before (i := i) (by omega) hi).1
  unfold tlen at h; omega

/-- The lines since the last head were each one step. -/
theorem stretch : ∀ {i p : Nat}, i ≤ rs.length → (st i).pc = p → p < len → p - headOf p ≤ i ∧ ∀ m ≤ p - headOf p, (st (i - m)).pc = p - m
  | i, 0, _, hp, _ => ⟨Nat.zero_le _, fun m hm => by
      obtain rfl : m = 0 := by simpa using hm
      simpa using hp⟩
  | i, p + 1, hi, hp, hl => by
    unfold headOf
    cases hc : cutOf (p + 1) with
    | some B => exact ⟨by simp, fun m hm => by
      obtain rfl : m = 0 := by simpa using hm
      simpa using hp⟩
    | none =>
      have h3 : p + 1 ≠ 6503 := fun h => by rw [h] at hc; exact absurd hc (by decide +kernel)
      simp only
      cases i with
      | zero => rw [T.pc0] at hp; rcases T.code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      | succ i =>
        have hq : (st i).pc = p := by
          rcases T.goes (i := i) (by omega) with h | ⟨-, h⟩
          · unfold len at hl; rcases T.code.cases with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
          · have := h (hp ▸ hc); omega
        obtain ⟨h1, h2⟩ := stretch (i := i) (p := p) (by omega) hq (by omega)
        have := headOf_le p
        refine ⟨by omega, fun m hm => ?_⟩
        cases m with
        | zero => exact hp
        | succ m => rw [show i + 1 - (m + 1) = i - m by omega, h2 m (by omega)]; omega

/-- A number that a step does not give stays. -/
theorem keep (hi : i < rs.length) (h1 : ¬(ans (st i).pc 0 ≤ v ∧ v < ans (st i).pc 8)) (h2 : ownBy (st (i + 1)).pc v = false) : ρ (i + 1) v = ρ i v := by
  rw [T.move hi, enter_other fun B hB => by unfold ownBy at h2; rw [hB] at h2; exact h2]
  simp only [bump, h1, ite_false]

/-- What a line gave. -/
theorem gave (hi : i < rs.length) {k r : Nat} (h : (Instr.dsts (line (st i).pc).2)[k]? = some r) (hk : k < 8) : ρ (i + 1) (ans (st i).pc k) = ((st (i + 1)).regs r).getD 0 := by
  have hl := T.pc_lt hi
  have hlow : ans (st i).pc k < 100000 := by unfold ans; unfold len at hl; omega
  have hb : bump (st i).pc (st (i + 1)) (ρ i) (ans (st i).pc k) = ((st (i + 1)).regs r).getD 0 := by
    simp only [bump]
    rw [ite_eq_left (by unfold ans; omega), show ans (st i).pc k - ans (st i).pc 0 = k by unfold ans; omega, h]; rfl
  rw [T.move hi]
  rcases T.goes hi with h1 | ⟨h1, -⟩
  · rw [h1, enter_end T.code, hb]
  · rw [enter_low hlow, hb]
    exact ((T.nx hi).on.1.next h1).2.1

/-- What the block's own numbers become. -/
theorem enters (hi : i < rs.length) {u : Term} (h : (v, some u) ∈ edge (st i).pc (st (i + 1)).pc) : ρ (i + 1) v = u.eval (bump (st i).pc (st (i + 1)) (ρ i)) := by
  have N := T.nx hi
  unfold edge at h
  cases hB : cutOf (st (i + 1)).pc with
  | none => rw [hB] at h; cases h
  | some B =>
    rw [hB] at h
    simp only [List.mem_filterMap, Prod.exists] at h
    obtain ⟨x, t, hx, h⟩ := h
    split at h
    · rename_i w
      cases ho : owns B w with
      | false => rw [ho] at h; cases h
      | true =>
        rw [ho] at h
        simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hu⟩ := h
        have hr : regOf w B.all = some x := by
          rcases T.goes hi with h1 | ⟨h1, -⟩
          · rw [h1] at hB; rw [owns_end T.code hB] at ho; cases ho
          · rcases ((cut_all (head_ok (N.on.1.next h1).2.1 hB).2).2.1 x _ hx).2 with ⟨_, h2, -, h3⟩ | ⟨-, h2⟩
            · cases h2; exact h3
            · rw [h2 w rfl] at ho; cases ho
        rw [T.move hi, enter_own hB ho hr]
        unfold allAt at hu
        rw [look_append] at hu
        cases h4 : look (evolve (st i).pc (bankAt (st i).pc)) x with
        | some u' => rw [h4] at hu; cases hu; rw [N.out h4]; rfl
        | none =>
          rw [h4, Option.none_or] at hu
          obtain ⟨⟨y, t, l⟩, h5, h6⟩ := List.mem_map.1 (mem_of_look hu)
          cases h6
          exact (N.out_may x _ l h5 h4).1
    · cases h

theorem enters' (hi : i < rs.length) (hp : (st i).pc = p) (hq : (st (i + 1)).pc = q) {l : List (Nat × Option Term)} (hl : edge p q = l) {u : Term} (h : (v, some u) ∈ l) : ρ (i + 1) v = u.eval (bump p (st (i + 1)) (ρ i)) := by
  subst hp hq hl; exact T.enters hi h

/-- **What holds at the heads**, edge by edge, from line 0 on. -/
theorem heads (F : Nat → Nat → Prop) (h0 : skip e ≤ rs.length → F 0 (skip e))
    (step : ∀ {i p q}, i < rs.length → p ∈ predT q → (st i).pc = p → (st (i + 1)).pc = q → (cutOf q).isSome → p - headOf p ≤ i → (∀ m ≤ p - headOf p, (st (i - m)).pc = p - m) → F (headOf p) (i - (p - headOf p)) → F q (i + 1)) :
    ∀ {i}, i ≤ rs.length → (st i).pc < tlen → (cutOf (st i).pc).isSome → F (st i).pc i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hl hc
  have hsk := T.skip_le hi hl
  by_cases hs : skip e = i
  · subst hs; rw [T.at_skip hi]; exact h0 hi
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hl' := T.lt_text (i := i) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := T.stretch (i := i) (by omega) rfl (T.pc_lt (by omega))
  have hh : (st (i - ((st i).pc - headOf (st i).pc))).pc = headOf (st i).pc := by
    have := headOf_le (st i).pc
    rw [h2 _ (le_refl _)]; omega
  refine step (by omega) ?_ rfl rfl hc h1 h2 ?_
  · rcases T.goes (i := i) (by omega) with h3 | ⟨h3, -⟩
    · exfalso
      have := T.code.cases
      unfold tlen at hl; omega
    · exact predT_ok hl' h3 hc
  · have := ih (i - ((st i).pc - headOf (st i).pc)) (by omega) (by omega) (by rw [hh]; exact (headOf_le _).trans_lt hl') (by rw [hh]; exact headOf_cut _)
    rw [hh] at this; exact this
end Way
end

end Lachesis.MegaMoeEightGpus
