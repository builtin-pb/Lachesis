import Kernels.MegaMoeEightGpus.Say

/-!
# Which warps come to which lines

A warp's number and its block's rank decide the branches that ask for them; `roleOf q` has a bit for each of the 32 pairs that come to head `q`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- Whether a term is of the rank and the warp alone. -/
def ofRole : Term → Bool
  | .lit _ => true
  | .var v => Nat.beq v 0 || Nat.beq v 284
  | .unary _ x | .part x _ _ | .disp x _ _ => ofRole x
  | .binary _ x y => ofRole x && ofRole y
  | .ternary _ x y z => ofRole x && ofRole y && ofRole z

/-- The numbers of role `j`, its warp `j / 2` and its rank `j % 2`. -/
def atRole (j : Nat) : Valuation := fun v => bif Nat.beq v 0 then j % 2 else bif Nat.beq v 284 then j / 2 else 0

/-- What decides the branch at line `p`, if the role does. -/
def fork (p : Nat) : Option (Nat × Term) := match line p with
  | (some (c, true), .bra t) => match look (bankAt p) c with
    | some u => bif ofRole u then some (t, u) else none
    | none => none
  | _ => none

/-- Whether role `j` may go from line `p` to `q`. -/
def may (f : Option (Nat × Term)) (p q j : Nat) : Bool := match f with
  | some (t, u) => bif Nat.beq (u.eval (atRole j)) 0 then Nat.beq q (p + 1) else Nat.beq q t
  | none => true

/-- The roles that come to a line, quoted. -/
def roleAt (p : Nat) : Nat := (bif Nat.blt p 1109 then (bif Nat.blt p 284 then (bif Nat.blt p 138 then (bif Nat.blt p 122 then (bif Nat.blt p 27 then (bif Nat.blt p 24 then 0 else 4294967295) else (bif Nat.blt p 117 then 3 else 4294967295)) else (bif Nat.blt p 126 then (bif Nat.blt p 124 then 15 else 12) else (bif Nat.blt p 127 then 0 else 12))) else (bif Nat.blt p 148 then (bif Nat.blt p 142 then (bif Nat.blt p 140 then 4294967280 else 4294967232) else (bif Nat.blt p 143 then 4294967040 else 192)) else (bif Nat.blt p 277 then (bif Nat.blt p 188 then 3 else 48) else (bif Nat.blt p 283 then 4294967295 else 65280)))) else (bif Nat.blt p 1088 then (bif Nat.blt p 854 then (bif Nat.blt p 800 then (bif Nat.blt p 286 then 4294967295 else 255) else (bif Nat.blt p 816 then 3 else 255)) else (bif Nat.blt p 860 then (bif Nat.blt p 856 then 243 else 3) else (bif Nat.blt p 875 then 12 else 255))) else (bif Nat.blt p 1095 then (bif Nat.blt p 1092 then (bif Nat.blt p 1090 then 4294967040 else 3840) else (bif Nat.blt p 1094 then 3072 else 0)) else (bif Nat.blt p 1104 then (bif Nat.blt p 1102 then 3072 else 4294963200) else (bif Nat.blt p 1106 then 4294950912 else (bif Nat.blt p 1107 then 4294901760 else 49152)))))) else (bif Nat.blt p 4591 then (bif Nat.blt p 2626 then (bif Nat.blt p 1954 then (bif Nat.blt p 1450 then (bif Nat.blt p 1211 then 16384 else 768) else (bif Nat.blt p 1952 then 3072 else 12288)) else (bif Nat.blt p 2390 then (bif Nat.blt p 1959 then 8192 else 4096) else (bif Nat.blt p 2394 then 12288 else 8192))) else (bif Nat.blt p 4032 then (bif Nat.blt p 3249 then (bif Nat.blt p 3245 then 16384 else 49152) else (bif Nat.blt p 4030 then 4294901760 else 4092788736)) else (bif Nat.blt p 4056 then (bif Nat.blt p 4045 then 50528256 else 202113024) else (bif Nat.blt p 4577 then 4294901760 else (bif Nat.blt p 4579 then 4244373504 else 202113024))))) else (bif Nat.blt p 5193 then (bif Nat.blt p 5143 then (bif Nat.blt p 5129 then (bif Nat.blt p 4604 then 50528256 else 4294901760) else (bif Nat.blt p 5131 then 4244373504 else 202113024)) else (bif Nat.blt p 5162 then (bif Nat.blt p 5156 then 50528256 else 4294901760) else (bif Nat.blt p 5187 then 196608 else 4294901760))) else (bif Nat.blt p 6483 then (bif Nat.blt p 5769 then (bif Nat.blt p 5206 then 196608 else 4294901760) else (bif Nat.blt p 5772 then 196608 else 4294901760)) else (bif Nat.blt p 6487 then (bif Nat.blt p 6486 then 3072 else 4294967295) else (bif Nat.blt p 6492 then 255 else (bif Nat.blt p 6502 then 4294901760 else 0)))))))

def roleOk (p : Nat) : Bool :=
  let m := roleAt p
  let f := fork p
  (Warp.succs p (line p).1 (line p).2).all fun q => (match f with
    | none => Nat.beq (Nat.land m (roleAt q)) m
    | some _ => (List.range 32).all fun j => !(m.testBit j) || !(may f p q j) || (roleAt q).testBit j)

theorem roles_ok : ((List.range tlen).all fun p => Nat.blt p 24 || roleOk p) = true := by decide +kernel

theorem eval_role {ρ : Valuation} {j : Nat} (h0 : ρ 0 = j % 2) (h1 : ρ 284 = j / 2) : ∀ {t : Term}, ofRole t = true → t.eval ρ = t.eval (atRole j)
  | .lit _, _ => rfl
  | .var v, h => by
    simp only [ofRole, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact h0
    · exact h1
  | .unary _ x, h => by simp only [Term.eval]; rw [eval_role h0 h1 (t := x) h]
  | .part x _ _, h => by simp only [Term.eval]; rw [eval_role h0 h1 (t := x) h]
  | .disp x _ _, h => by simp only [Term.eval]; rw [eval_role h0 h1 (t := x) h]
  | .binary _ x y, h => by
    simp only [ofRole, Bool.and_eq_true] at h
    simp only [Term.eval]; rw [eval_role h0 h1 h.1, eval_role h0 h1 h.2]
  | .ternary _ x y z, h => by
    simp only [ofRole, Bool.and_eq_true] at h
    simp only [Term.eval]; rw [eval_role h0 h1 h.1.1, eval_role h0 h1 h.1.2, eval_role h0 h1 h.2]

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

/-- A branch that the role decides goes where it says. -/
theorem may_go (hi : i < rs.length) (h0 : ρ i 0 = j % 2) (h1 : ρ i 284 = j / 2) : may (fork (st i).pc) (st i).pc (st (i + 1)).pc j = true := by
  have N := T.nx hi
  unfold fork
  split
  · rename_i c t hl
    split
    · rename_i u hu
      cases hr : ofRole u with
      | false => rfl
      | true =>
        obtain ⟨v, h2, h3, -⟩ := N.branch hl
        have h4 := N.on.2 hu
        rw [h2] at h4
        rw [eval_role h0 h1 hr] at h4
        cases h4
        simp only [Bool.cond_true, may, beq_dec, h3]
        by_cases hz : u.eval (atRole j) = 0 <;> simp [hz]
    · rfl
  · rfl

/-- The first line that a warp's number comes from is left once. -/
theorem past23 : ∀ {i}, skip e ≤ i → i ≤ rs.length → 24 ≤ (st i).pc → ∀ {m}, i ≤ m → m ≤ rs.length → 24 ≤ (st m).pc := by
  have h : ((List.range tlen).all fun p => Nat.blt p 24 || (Warp.succs p (line p).1 (line p).2).all fun q => Nat.ble 24 q) = true := by decide +kernel
  intro i hs hi hp m hm hl
  induction m, hm using Nat.le_induction with
  | base => exact hp
  | succ m hm ih =>
    have h2 := ih (by omega)
    rcases T.goes (i := m) (by omega) with h3 | ⟨h3, -⟩
    · rw [h3]; rcases T.code.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
    · have h4 := List.all_eq_true.1 h _ (List.mem_range.2 (T.lt_text (i := m) (by omega) (by omega)))
      rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq] at h4
      have := List.all_eq_true.1 (h4.resolve_left (by omega)) _ h3
      simpa [ble_dec] using this

/-- No number below the blocks' own is a block's. -/
theorem ownBy_low {i v : Nat} (hi : i < rs.length) (hv : v < 100000) : ownBy (st (i + 1)).pc v = false := by
  unfold ownBy; split
  · rename_i B hB
    rcases T.goes hi with h6 | ⟨h6, -⟩
    · rw [h6] at hB; exact owns_end T.code hB v
    · have hc := (cut_all (head_ok ((T.nx hi).on.1.next h6).2.1 hB).2).1
      simp only [owns, ble_dec, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
  · rfl

/-- **A thread's role**: its warp's number stays, and it comes to its role's lines alone. -/
theorem role {I : Nat} (hI : I ≤ rs.length) (hj : j < 32) (h0 : ∀ i ≤ rs.length, ρ i 0 = j % 2) (h1 : ∀ i < I, (st i).pc = 23 → ((st (i + 1)).regs 27) = some (j / 2)) :
    ∀ {i}, skip e ≤ i → i ≤ I → 24 ≤ (st i).pc → ρ i 284 = j / 2 ∧ ((st i).pc < tlen → (roleAt (st i).pc).testBit j = true) := by
  intro i hs
  induction i, hs using Nat.le_induction with
  | base => intro hi h; rw [T.at_skip (by omega)] at h; omega
  | succ i hs ih =>
    intro hi hp
    have hl := T.lt_text (i := i) hs (by omega)
    by_cases h2 : 24 ≤ (st i).pc
    · obtain ⟨h3, h4⟩ := ih (by omega) h2
      refine ⟨by rw [T.keep (by omega) (by unfold ans; omega) (T.ownBy_low (by omega) (by decide)), h3], fun h5 => ?_⟩
      rcases T.goes (i := i) (by omega) with h6 | ⟨h6, -⟩
      · have := T.code.cases; unfold tlen at h5; omega
      · have h7 := List.all_eq_true.1 roles_ok _ (List.mem_range.2 hl)
        rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq] at h7
        have h9 := List.all_eq_true.1 (h7.resolve_left (by omega)) _ h6
        have h10 := h4 hl
        have hm := T.may_go (i := i) (j := j) (by omega) (h0 i (by omega)) h3
        split at h9
        · rw [beq_dec, decide_eq_true_eq] at h9
          have : (Nat.land (roleAt (st i).pc) (roleAt (st (i + 1)).pc)).testBit j = true := by rw [h9]; exact h10
          change ((roleAt (st i).pc) &&& (roleAt (st (i + 1)).pc)).testBit j = true at this
          rw [Nat.testBit_and, Bool.and_eq_true] at this
          exact this.2
        · rename_i f hf
          have := List.all_eq_true.1 h9 j (List.mem_range.2 hj)
          rw [h10, hm] at this; simpa using this
    · have h3 : (st i).pc = 23 ∧ (st (i + 1)).pc = 24 := by
        have h : ((List.range 24).all fun p => plain (line p).2 && !(line p).2.holds) = true := by decide +kernel
        have h8 := List.all_eq_true.1 h _ (List.mem_range.2 (by omega : (st i).pc < 24))
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h8
        have := (T.nx (by omega : i < rs.length)).straight (g := (line (st i).pc).1) (i := (line (st i).pc).2) rfl h8.1 (.inl h8.2)
        omega
      refine ⟨?_, fun _ => ?_⟩
      · have h4 := h1 i (by omega) h3.1
        have h5 : (Instr.dsts (line (st i).pc).2)[0]? = some 27 := by rw [h3.1]; decide +kernel
        have := T.gave (by omega) h5 (by decide)
        rw [h3.1, h4] at this; exact this
      · rw [h3.2]
        have : ∀ j < 32, (roleAt 24).testBit j = true := by decide +kernel
        exact this j hj
end Way
end Lachesis.MegaMoeEightGpus
