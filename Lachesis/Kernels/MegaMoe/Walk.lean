import Kernels.MegaMoe.Preds

/-!
# Following a thread between the heads of blocks

Between two heads a thread goes line by line (`Tape.stretch`). Entering a head, it takes the block's own numbers from the registers it comes with (`edge`), and all others stay (`Tape.keep`). So what holds at the heads is proved edge by edge (`Tape.heads`), whatever the thread is told. -/

namespace Lachesis.MegaMoe
open Front Flow Warp

set_option maxRecDepth 100000

/-- The last head up to a line. -/
def headOf : Nat → Nat
  | 0 => 0
  | p + 1 => match cutOf (p + 1) with | some _ => p + 1 | none => headOf p

theorem headOf_le : ∀ p, headOf p ≤ p
  | 0 => le_refl _
  | p + 1 => by unfold headOf; split <;> [exact le_refl _; exact (headOf_le p).trans (Nat.le_succ p)]

/-- What a block's own numbers become on the way from line `p` to its head `q`. -/
def edge (p q : Nat) : List (Nat × Option Term) := match cutOf q with
  | some B => B.bank.filterMap fun (x, t) => match t with
    | .var v => bif own B v then some (v, look (evolve p (bankAt p)) x) else none
    | _ => none
  | none => []

def ownBy (q v : Nat) : Bool := match cutOf q with | some B => own B v | none => false

section
variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

/-- A thread's tape with what every use of it needs. -/
structure Way (e : Env Nat Loc) (rs : List Rec) (z : State) (st : Nat → State) (ρ : Nat → Valuation) : Prop extends Tape e rs z st ρ where
  code : e.code = (List.range len).map line
  small : e.window < 2 ^ 32
  entry : e.entry = 0

namespace Way
variable (T : Way e rs z st ρ) {i p q v : Nat}
include T

theorem nx (hi : i < rs.length) : Nx e (ρ i) (st i) rs[i] (st (i + 1)) := T.toTape.nx T.code T.small (List.getElem?_eq_getElem hi)
theorem nx' {r : Rec} (hi : rs[i]? = some r) : Nx e (ρ i) (st i) r (st (i + 1)) := T.toTape.nx T.code T.small hi
theorem pc0 : (st 0).pc = 0 := by rw [T.start.1]; exact T.entry
theorem pc_lt (hi : i < rs.length) : (st i).pc < len := (T.nx hi).lt

theorem goes (hi : i < rs.length) : (st (i + 1)).pc = len ∨ (st (i + 1)).pc ∈ Warp.succs (st i).pc (line (st i).pc).1 (line (st i).pc).2 ∧ (cutOf (st (i + 1)).pc = none → (st (i + 1)).pc = (st i).pc + 1) := by
  have N := T.nx hi
  rcases N.to with h | h
  · right
    refine ⟨h, fun hn => ?_⟩
    rcases (N.on.1.next h).2.2 with ⟨B, hB, -⟩ | ⟨-, h⟩
    · rw [hB] at hn; cases hn
    · exact h
  · exact .inl h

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
      simp only
      cases i with
      | zero => rw [T.pc0] at hp; cases hp
      | succ i =>
        have hq : (st i).pc = p := by
          rcases T.goes (i := i) (by omega) with h | ⟨-, h⟩
          · omega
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
  · rw [h1, enter_end, hb]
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
      cases ho : own B w with
      | false => rw [ho] at h; cases h
      | true =>
        rw [ho] at h
        simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hu⟩ := h
        have hr : regOf w B.bank = some x := by
          rcases T.goes hi with h1 | ⟨h1, -⟩
          · rw [h1, show cutOf len = none by decide +kernel] at hB; cases hB
          · have hc := (head_ok (N.on.1.next h1).2.1 hB).2
            unfold cutOk at hc
            simp only [Bool.and_eq_true, List.all_eq_true] at hc
            have := (hc.1.2 _ hx).2
            simp only [ho, Bool.cond_true] at this
            split at this
            · rename_i y hy; rw [beq_dec, decide_eq_true_eq] at this; rw [hy, this]
            · cases this
        rw [T.move hi]
        simp only [enter, hB, ho, Bool.cond_true, hr, Option.bind_some]
        rw [N.out hu]; rfl
    · cases h

theorem enters' (hi : i < rs.length) (hp : (st i).pc = p) (hq : (st (i + 1)).pc = q) {l : List (Nat × Option Term)} (hl : edge p q = l) {u : Term} (h : (v, some u) ∈ l) : ρ (i + 1) v = u.eval (bump p (st (i + 1)) (ρ i)) := by
  subst hp hq hl; exact T.enters hi h

/-- **What holds at the heads**, edge by edge. -/
theorem heads (F : Nat → Nat → Prop) (h0 : F 0 0)
    (step : ∀ {i p q}, i < rs.length → p ∈ predT q → (st i).pc = p → (st (i + 1)).pc = q → (cutOf q).isSome → p - headOf p ≤ i → (∀ m ≤ p - headOf p, (st (i - m)).pc = p - m) → F (headOf p) (i - (p - headOf p)) → F q (i + 1)) :
    ∀ {i}, i ≤ rs.length → (cutOf (st i).pc).isSome → F (st i).pc i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hc
  cases i with
  | zero => rw [T.pc0]; exact h0
  | succ i =>
    have hl := T.pc_lt (i := i) (by omega)
    obtain ⟨h1, h2⟩ := T.stretch (i := i) (by omega) rfl hl
    have hh : (st (i - ((st i).pc - headOf (st i).pc))).pc = headOf (st i).pc := by
      have := headOf_le (st i).pc
      rw [h2 _ (le_refl _)]; omega
    refine step (by omega) ?_ rfl rfl hc h1 h2 ?_
    · rcases T.goes (i := i) (by omega) with h3 | ⟨h3, -⟩
      · rw [h3] at hc; exact absurd hc (by decide +kernel)
      · exact predT_ok hl h3 hc
    · have := ih (i - ((st i).pc - headOf (st i).pc)) (by omega) (by omega) (by
        rw [hh]
        have key : ∀ p, (cutOf (headOf p)).isSome := by
          intro p
          induction p with
          | zero => decide +kernel
          | succ p ih => unfold headOf; split <;> [(rename_i B hB; rw [hB]; rfl); exact ih]
        exact key _)
      rw [hh] at this; exact this
end Way
end

theorem Setup.way {k : KLaunch} {d : KDecoded} {C : Call} (h : Setup k d C) {t : Thread k} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Tape (env k d t) rs z st ρ) : Way (env k d t) rs z st ρ :=
  ⟨T, h.codeEq t, h.win_lt t, rfl⟩

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.Way.heads
