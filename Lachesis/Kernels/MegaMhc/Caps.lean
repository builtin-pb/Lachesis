import Kernels.MegaMhc.Marks
import Kernels.MegaMhc.Course

/-! # Upper bounds of terms -/

namespace Lachesis.MegaMhc
open Front Flow

/-- An upper bound of a term's numbers where each variable `v` is at most `B v`. -/
def _root_.Lachesis.Flow.Term.cap (B : Nat → Option Nat) : Term → Option Nat
  | .lit n => some n
  | .var v => B v
  | .disp x 32 k => (cap B x).bind fun a => bif decide (0 ≤ k) then some (a + k.toNat) else none
  | .binary (.shl 32) x (.lit k) => (cap B x).bind fun a => bif Nat.blt k 32 then some (a * 2 ^ k) else none
  | .binary (.shr 32 false) x (.lit k) => (cap B x).bind fun a => bif Nat.blt k 32 && Nat.blt a (2 ^ 32) then some (a / 2 ^ k) else none
  | .binary (.add 32) x y => (cap B x).bind fun a => (cap B y).bind fun b => some (a + b)
  | .binary (.and 32) x (.lit k) => match cap B x with | some a => some (Nat.min a k) | none => some k
  | .binary (.or 32) x y | .binary (.xor 32) x y => (cap B x).bind fun a => (cap B y).bind fun b => some (2 ^ (Nat.log2 (Nat.max a b) + 1) - 1)
  | .binary (.mulHi 32 false) x (.lit k) => (cap B x).bind fun a => bif Nat.blt a (2 ^ 32) && Nat.blt k (2 ^ 32) then some (a * k / 2 ^ 32) else none
  | _ => none

theorem le_pow_log {a b x : Nat} (hx : x ≤ a ∨ x ≤ b) : x < 2 ^ (Nat.log2 (Nat.max a b) + 1) := by
  have h1 : Nat.max a b < 2 ^ (Nat.log2 (Nat.max a b) + 1) := Nat.lt_log2_self
  have h2 : x ≤ Nat.max a b := hx.elim (fun h => h.trans (Nat.le_max_left ..)) fun h => h.trans (Nat.le_max_right ..)
  omega

theorem _root_.Lachesis.Flow.Term.cap_ok {B : Nat → Option Nat} {ρ : Valuation} (hB : ∀ v n, B v = some n → ρ v ≤ n) (t : Term) : ∀ {n : Nat}, t.cap B = some n → t.eval ρ ≤ n := by
  induction t using Term.cap.induct (B := B) with
  | case1 m => intro n h; cases h; exact le_rfl
  | case2 v => intro n h; exact hB v n h
  | case3 x k ih =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff, Bool.cond_eq_ite, decide_eq_true_eq] at h
    obtain ⟨a, h1, h2⟩ := h
    split at h2 <;> cases h2
    have := ih h1
    change ofInt 32 ((x.eval ρ : Int) + k) ≤ _
    unfold ofInt; omega
  | case4 x k ih =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff, Bool.cond_eq_ite, Nat.blt_eq] at h
    obtain ⟨a, h1, h2⟩ := h
    split at h2 <;> cases h2
    rename_i hk
    have := ih h1
    change (x.eval ρ <<< Nat.min (k % 2 ^ 32) 32) % 2 ^ 32 ≤ _
    rw [Nat.mod_eq_of_lt (a := k) (by omega), show Nat.min k 32 = k from Nat.min_eq_left (by omega), Nat.shiftLeft_eq]
    exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right _ this)
  | case5 x k ih =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨a, h1, h2⟩ := h
    split at h2 <;> cases h2
    rename_i hk
    have := ih h1
    change (x.eval ρ % 2 ^ 32) >>> Nat.min (k % 2 ^ 32) 32 ≤ _
    rw [Nat.mod_eq_of_lt (a := k) (by omega), show Nat.min k 32 = k from Nat.min_eq_left (by omega), Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right ((Nat.mod_le _ _).trans this)
  | case6 x y ih1 ih2 =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, h3⟩ := h
    cases h3
    exact (Nat.mod_le _ _).trans (Nat.add_le_add (ih1 h1) (ih2 h2))
  | case7 x k a h1 ih =>
    intro n h
    simp only [Term.cap, h1, Option.some.injEq] at h
    subst h
    exact (Nat.mod_le _ _).trans (Nat.le_min.2 ⟨Nat.and_le_left.trans (ih h1), Nat.and_le_right⟩)
  | case8 x k h1 ih =>
    intro n h
    simp only [Term.cap, h1, Option.some.injEq] at h
    subst h
    exact (Nat.mod_le _ _).trans Nat.and_le_right
  | case9 x y ih1 ih2 =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, h3⟩ := h
    cases h3
    have := Nat.or_lt_two_pow (le_pow_log (b := b) (.inl (ih1 h1))) (le_pow_log (a := a) (.inr (ih2 h2)))
    exact (Nat.mod_le _ _).trans (Nat.le_sub_one_of_lt this)
  | case10 x y ih1 ih2 =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, h3⟩ := h
    cases h3
    have := Nat.xor_lt_two_pow (le_pow_log (b := b) (.inl (ih1 h1))) (le_pow_log (a := a) (.inr (ih2 h2)))
    exact (Nat.mod_le _ _).trans (Nat.le_sub_one_of_lt this)
  | case11 x k ih =>
    intro n h
    simp only [Term.cap, Option.bind_eq_some_iff, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨a, h1, h2⟩ := h
    split at h2 <;> cases h2
    rename_i hk
    have := ih h1
    change ofInt 32 (((x.eval ρ % 2 ^ 32) * (k % 2 ^ 32) : Nat) / 2 ^ 32) ≤ _
    rw [Nat.mod_eq_of_lt (show x.eval ρ < 2 ^ 32 by omega), Nat.mod_eq_of_lt hk.2]
    have h3 : x.eval ρ * k / 2 ^ 32 ≤ a * k / 2 ^ 32 := Nat.div_le_div_right (Nat.mul_le_mul_right _ this)
    generalize x.eval ρ * k = z at *
    unfold ofInt; omega
  | case12 => intro n h; simp [Term.cap] at h

/-- A term whose numbers eight divides. -/
def _root_.Lachesis.Flow.Term.eight : Term → Bool
  | .lit n => Nat.beq (n % 8) 0
  | .binary (.shl 32) _ (.lit k) => Nat.ble 3 k && Nat.blt k 32
  | .binary (.add 32) x y => eight x && eight y
  | _ => false
theorem _root_.Lachesis.Flow.Term.eight_ok (ρ : Valuation) (t : Term) : t.eight = true → t.eval ρ % 8 = 0 := by
  induction t using Term.eight.induct with
  | case1 n => intro h; exact Nat.eq_of_beq_eq_true h
  | case2 x k =>
    intro h
    simp only [Term.eight, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    change (x.eval ρ <<< Nat.min (k % 2 ^ 32) 32) % 2 ^ 32 % 8 = 0
    rw [Nat.mod_eq_of_lt (a := k) (by omega), show Nat.min k 32 = k from Nat.min_eq_left (by omega), Nat.shiftLeft_eq, show k = 3 + (k - 3) by omega, Nat.pow_add, Nat.mul_left_comm]
    omega
  | case3 x y ih1 ih2 =>
    intro h
    simp only [Term.eight, Bool.and_eq_true] at h
    have := ih1 h.1; have := ih2 h.2
    change (x.eval ρ + y.eval ρ) % 2 ^ 32 % 8 = 0
    omega
  | case4 => intro h; simp [Term.eight] at h

/-! ## The numbers of a thread's legs -/
/-- What the numbers of a leg are at most: a lane, a block, a warp, a split, its tile and place. -/
def most (v : Nat) : Option Nat :=
  if v = 1 then some 31 else if v = 2 then some 147 else if v = 3 then some 23 else if v = 9 then some 1048576 else if v = 13 then some 65536 else if v = 14 then some 19 else none

theorem Who.low_most {u : Who} (f : Fits u) {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) {v n : Nat} (hv : most v = some n) : u.low x.2 v ≤ n := by
  have hb := f.b; have hw := f.w; have hl := f.l
  have hs : u.b + 148 * u.splits + 148 ≤ 1048576 := by have := f.rows; unfold splits tiles; omega
  have hd : x.2.d ≤ 1048576 := by
    have h0 : ∀ {q bit}, q ≤ u.splits → (u.split q bit).d ≤ 1048576 := fun {q bit} hq => by change u.b + 148 * q ≤ _; omega
    have h1 : ∀ {i r}, (u.spell i r).d ≤ 1048576 := by intro i r; change u.b ≤ _; omega
    have h2 : u.done.d ≤ 1048576 := by unfold done; split <;> [(split <;> exact h0 (by omega)); exact h1]
    have hg : ∀ {n x}, u.gate n = some x → x.2.d ≤ 1048576 := by
      intro n x h
      unfold gate at h
      split at h
      · cases h; exact h2
      · split at h
        · split at h <;> cases h; exact h2
        · unfold round at h
          split at h
          · cases h; exact h2
          split at h
          · cases h; exact h2
          split at h <;> cases h; exact h2
    unfold sched at h
    split at h
    · cases h; exact Nat.zero_le _
    split at h
    · rename_i h7 hi
      cases h
      generalize j - 7 = i at hi
      unfold turns at hi
      unfold turn
      by_cases h3 : u.w < 16
      · have h4 : i < 6 * u.splits → i / 6 ≤ u.splits := by omega
        (repeat' split) <;> (repeat' split at hi) <;> first | omega | exact h0 (by omega)
      · simp only [show ¬u.w = 0 by omega, show ¬u.w = 1 by omega, show ¬u.w = 2 by omega, show ¬u.w = 3 by omega, show ¬u.w < 12 by omega, h3, ite_false]
        exact h1
    · unfold tail at h
      split at h
      · split at h
        · cases h; exact h2
        · split at h <;> cases h; exact h2
      · split at h
        · split at h
          · cases h; exact h2
          · exact hg h
        · exact hg h
  unfold most at hv
  split at hv
  · rename_i e; subst e; cases hv; change u.l ≤ _; omega
  split at hv
  · rename_i e; subst e; cases hv; change u.b ≤ _; omega
  split at hv
  · rename_i e; subst e; cases hv; change u.w ≤ _; omega
  split at hv
  · rename_i e; subst e; cases hv; exact hd
  split at hv
  · rename_i e; subst e; cases hv; change x.2.d / 20 ≤ _; omega
  split at hv
  · rename_i e; subst e; cases hv; change x.2.d % 20 ≤ _; omega
  · cases hv

/-! ## The copies that signal a word -/
/-- The coordinates of a buffer's tensor. -/
def Buf.rank : Buf → Nat
  | .residual | .newResidual | .fn => 3
  | _ => 2
theorem Buf.rank_eq (t : Nat) (b : Buf) (hb : b ∈ tiled) : (axesOf t b).length = b.rank := by revert b; simp only [tiled, List.mem_cons, List.not_mem_nil, or_false]; rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- What a copy's numbers are: a place in shared memory below the words, a tensor and its coordinates. -/
def Copies (as : List Term) (a bytes : Nat) : Bool :=
  match as with
  | .lit d :: .lit s :: rest =>
    let i := (s - paramGeneric) / slotSize - 1
    Nat.beq s (paramGeneric + (i + 1) * slotSize) && Nat.ble 1024 d && Nat.beq ((d - 1024) % 128) 0 && decide (rest = rest.dropLast ++ [.lit a]) &&
      match tiled[i]? with
      | some b => Nat.beq bytes b.box && Nat.ble (d - 1024 + b.box) 226304 && Nat.beq rest.dropLast.length b.rank && (rest.dropLast.headD (.lit 0)).eight &&
          rest.dropLast.all fun t => match t.cap most with | some n => Nat.blt n (2 ^ 31) | none => false
      | none => false
  | _ => false
set_option maxRecDepth 100000 in
private theorem copies_all : (Tag.all.all fun t => t.log.items.all fun it => match it.mark with | some ⟨_, a, .cp b⟩ => Copies it.args a b | _ => true) = true := by decide +kernel
theorem Tag.mark_copy {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) {m : Mark} (hm : it.mark = some m) {b : Nat} (hb : m.k = .cp b) : Copies it.args m.a b = true := by
  have := List.all_eq_true.1 (List.all_eq_true.1 copies_all t (Tag.mem_all t h)) it hi
  obtain ⟨o, a, k⟩ := m
  cases hb
  rw [hm] at this; exact this
set_option maxRecDepth 100000 in
private theorem loops_all : (Tag.all.all fun t => t.log.items.all fun it => match (lines it.pc).2 with | .waitLoop _ _ d _ _ _ _ p _ _ => Nat.beq d p | _ => true) = true := by decide +kernel
theorem Tag.mark_loop {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (a b d c e f g p i j) (hl : (lines it.pc).2 = .waitLoop a b d c e f g p i j) : d = p := by
  have := List.all_eq_true.1 (List.all_eq_true.1 loops_all t (Tag.mem_all t h)) it hi
  rw [hl] at this; exact Nat.eq_of_beq_eq_true this
end Lachesis.MegaMhc
