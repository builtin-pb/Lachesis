import Kernels.GatedDelta.TruthTab

/-! # The tables hold of the text -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

def inS : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (a, b) :: I, p => (Nat.ble a p && Nat.ble p b) || inS I p

def regsOf : List (Src Nat) → List Nat
  | [] => []
  | .reg r :: l | .disp r _ _ :: l => r :: regsOf l
  | _ :: l => regsOf l

/-- A line reads registers where they are still read, writes where the table says, and is guarded only if a branch. -/
noncomputable def lineOk (p : Nat) : Bool :=
  let l := line p
  fits l.2 && (l.1.isNone || (match l.2 with | .bra _ => true | _ => false)) &&
  ((regsOf (Guard.srcs l.1 ++ l.2.srcs)).all fun r => Nat.blt r regs && inS (spanOf r) p) &&
  ((Instr.dsts l.2).all fun r => (defsOf r).contains p) &&
  (match l.2 with | .bra q => jumps.contains (p, q) | _ => true) && (Nat.blt (p + 1) Site.length || stops.contains p)

noncomputable def stopOk (p : Nat) : Bool := let l := line p; !(succs p l.1 l.2).contains (p + 1)

/-- Every way into `I` from outside is one of `X`. -/
def closed (I X : List (Nat × Nat)) : Bool :=
  (I.all fun (a, _) => Nat.beq a 0 || inS I (a - 1) || X.contains (a - 1, a) || stops.contains (a - 1)) &&
  jumps.all fun (p, q) => !inS I q || inS I p || X.contains (p, q)

/-- A stretch that no branch leads into needs its first line alone. -/
def regOk (r : Nat) : Bool := match spanOf r with
  | [] => true
  | (a, b) :: I => (match I with | [] => Nat.beq ((targetTab >>> a) % 2 ^ (b + 1 - a)) 0 && Nat.blt 0 a && (defsOf r).contains (a - 1) | _ => false) ||
    closed ((a, b) :: I) ((defsOf r).map fun d => (d, d + 1)) && (!inS ((a, b) :: I) 0 || Nat.blt r 8)

theorem targets_ok : jumps.all (fun (_, q) => targetTab.testBit q) = true := by decide +kernel
theorem stops_ok : stops.all stopOk = true := by decide +kernel
theorem lines0 : (List.range' 0 2000).all lineOk = true := by decide +kernel
theorem lines1 : (List.range' 2000 2000).all lineOk = true := by decide +kernel
theorem lines2 : (List.range' 4000 2000).all lineOk = true := by decide +kernel
theorem lines3 : (List.range' 6000 1598).all lineOk = true := by decide +kernel
theorem regs0 : (List.range' 0 1700).all regOk = true := by decide +kernel
theorem regs1 : (List.range' 1700 1700).all regOk = true := by decide +kernel
theorem regs2 : (List.range' 3400 1700).all regOk = true := by decide +kernel
theorem regs3 : (List.range' 5100 1700).all regOk = true := by decide +kernel
theorem regs4 : (List.range' 6800 1670).all regOk = true := by decide +kernel

theorem pieces {P : Nat → Bool} {n k m p : Nat} (hn : 0 < n) (h : ∀ j < k, (List.range' (n * j) (min n (m - n * j))).all P = true) (hm : m ≤ n * k) (hp : p < m) : P p = true := by
  refine List.all_eq_true.1 (h (p / n) (Nat.div_lt_of_lt_mul (hp.trans_le hm))) p (List.mem_range'_1.2 ⟨Nat.mul_div_le p n, ?_⟩)
  have := Nat.div_add_mod p n; have := Nat.mod_lt p hn; omega

theorem line_ok {p : Nat} (hp : p < Site.length) : lineOk p = true := by
  refine pieces (n := 2000) (k := 4) (m := Site.length) (by decide) (fun j hj => ?_) (by decide) hp
  interval_cases j
  exacts [lines0, lines1, lines2, lines3]

theorem reg_ok {r : Nat} (hr : r < regs) : regOk r = true := by
  refine pieces (n := 1700) (k := 5) (m := regs) (by decide) (fun j hj => ?_) (by decide) hr
  interval_cases j
  exacts [regs0, regs1, regs2, regs3, regs4]

theorem inS_iff {I : List (Nat × Nat)} {p : Nat} : inS I p = true ↔ ∃ z ∈ I, z.1 ≤ p ∧ p ≤ z.2 := by
  induction I with
  | nil => simp [inS]
  | cons z I ih => obtain ⟨a, b⟩ := z; simp [inS, ih]

theorem mem_regsOf {l : List (Src Nat)} {a : Src Nat} (h : a ∈ l) {r : Nat} (hr : a.reg? = some r ∨ ∃ w k, a = .disp r w k) : r ∈ regsOf l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · rcases hr with hr | ⟨w, k, rfl⟩
      · cases a <;> simp [Src.reg?, regsOf] at hr ⊢ <;> simp [hr]
      · simp [regsOf]
    · cases b <;> simp [regsOf, ih h']

structure LineOk (p : Nat) (g : Guard Nat) (i : Instr Nat) : Prop where
  fits : fits i = true
  bare : g = none ∨ ∃ q, i = .bra q
  reads : ∀ r ∈ regsOf (Guard.srcs g ++ i.srcs), r < regs ∧ inS (spanOf r) p = true
  writes : ∀ r ∈ Instr.dsts i, p ∈ defsOf r
  jump : ∀ q, i = .bra q → (p, q) ∈ jumps

theorem line_is {p : Nat} (hp : p < Site.length) : LineOk p (line p).1 (line p).2 := by
  have h := line_ok hp
  unfold lineOk at h
  generalize line p = l at h
  obtain ⟨g, i⟩ := l
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  refine ⟨h1, h2.imp_right fun h => ?_, h3, h4, fun q hq => ?_⟩
  · split at h
    · exact ⟨_, rfl⟩
    · cases h
  · subst hq; simpa using h5

/-- **A way into a stretch** comes from it, or is one of those named. -/
theorem closed_in {I X : List (Nat × Nat)} (h : closed I X = true) {p q : Nat} (hp : p < Site.length) (hq : q ∈ succs p (line p).1 (line p).2)
    (hI : inS I q = true) : inS I p = true ∨ (p, q) ∈ X := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hl := line_is hp
  have key : q = p + 1 ∨ (line p).2 = .bra q := by
    generalize line p = l at hq hl; obtain ⟨g, i⟩ := l
    have := hl.fits
    cases i <;> simp [succs, fits] at hq this <;> first | exact .inl hq | exact .inl hq.2 | skip
    split at hq
    · exact .inr (by simp at hq; rw [hq])
    · simp at hq; exact hq.symm.imp id fun h => by rw [h]
  rcases key with rfl | hb
  · obtain ⟨⟨a, b⟩, hz, h3, h4⟩ := inS_iff.1 hI
    by_cases ha : a = p + 1
    · subst ha
      rcases h1 _ hz with ((h | h) | h) | h
      · cases h
      · exact .inl h
      · exact .inr h
      · have := List.all_eq_true.1 stops_ok _ h
        simp only [stopOk, Nat.add_sub_cancel, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
        exact absurd hq this
    · exact .inl (inS_iff.2 ⟨_, hz, by simp at h3 h4 ⊢; omega⟩)
  · rcases h2 _ (hl.jump q hb) with (h | h) | h
    · rw [hI] at h; cases h
    · exact .inl h
    · exact .inr h

theorem no_target {a b q : Nat} (h : (targetTab >>> a) % 2 ^ (b + 1 - a) = 0) (h1 : a ≤ q) (h2 : q ≤ b) : targetTab.testBit q = false := by
  have : ((targetTab >>> a) % 2 ^ (b + 1 - a)).testBit (q - a) = false := by rw [h]; exact Nat.zero_testBit _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at this
  simpa [show q - a < b + 1 - a by omega, show a + (q - a) = q by omega] using this

/-- **A register is written before it is read**, on every way through the text. -/
theorem span_in {r p q : Nat} (hr : r < regs) (hp : p < Site.length) (hq : q ∈ succs p (line p).1 (line p).2)
    (hI : inS (spanOf r) q = true) : inS (spanOf r) p = true ∨ p ∈ defsOf r := by
  have h := reg_ok hr
  unfold regOk at h
  have fin : closed (spanOf r) ((defsOf r).map fun d => (d, d + 1)) = true → inS (spanOf r) p = true ∨ p ∈ defsOf r := fun hc => by
    refine (closed_in hc hp hq hI).imp_right fun hm => ?_
    obtain ⟨d, h1, h2⟩ := List.mem_map.1 hm
    cases h2; exact h1
  split at h
  · rename_i hs; rw [hs] at hI; cases hI
  · rename_i a b I hs
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.contains_iff_mem] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine fin ?_
        rw [hs]
        simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, Nat.beq_eq, List.mem_singleton, forall_eq, List.mem_map]
        refine ⟨.inl (.inr ⟨_, h3, by rw [Nat.sub_add_cancel h2]⟩), fun ⟨u, v⟩ hj => .inl (.inl ?_)⟩
        by_contra hv
        obtain ⟨z, hz, h4, h5⟩ := inS_iff.1 (Bool.not_eq_false _ ▸ hv)
        obtain rfl := List.mem_singleton.1 hz
        have : targetTab.testBit v = true := List.all_eq_true.1 targets_ok _ hj
        rw [no_target h1 h4 h5] at this; cases this
      · cases h
    · exact fin (hs ▸ h.1)

theorem span_first {r : Nat} (hr : r < regs) (h0 : inS (spanOf r) 0 = true) : r < 8 := by
  have h := reg_ok hr
  unfold regOk at h
  split at h
  · rename_i hs; rw [hs] at h0; cases h0
  · rename_i a b I hs
    rw [hs] at h0
    simp only [Bool.and_eq_true, Bool.or_eq_true, h0, Bool.not_true, Bool.false_eq_true, false_or] at h
    rcases h with h | h
    · split at h
      · simp only [Bool.and_eq_true, Nat.blt_eq] at h
        simp [inS] at h0; omega
      · cases h
    · simpa using h.2

end Lachesis.GatedDelta
