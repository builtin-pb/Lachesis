import Kernels.MegaMoeEightGpus.Engine

/-!
# Registers that a way may leave unset

The text enters five of its loops with registers that only a later line writes, and reads them where a jump says that it has. A block's bank says apart which these are (`May`): each with its term, and with a literal, a term and whether it is not zero, under which the register is set. A jump taken or not gives a literal too (`fact`), and so each read finds its register set.
-/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

/-- A term and whether it is not zero. -/
abbrev Lit := Term × Bool

def Lit.Holds (ρ : Valuation) (l : Lit) : Prop := decide (l.1.eval ρ ≠ 0) = l.2

/-- Registers that hold their terms' values where their literals hold; else they may be unset, and their terms 0. -/
abbrev May := List (Nat × Term × Lit)

/-- What holds of them, but of those that the block has written since. -/
def HasM (ρ : Valuation) (b : Bk) (m : May) (s : State) : Prop := ∀ x t l, (x, t, l) ∈ m → look b x = none → (s.regs x).getD 0 = t.eval ρ ∧ (l.Holds ρ → (s.regs x).isSome)

/-- `≥` is said as not `<`. -/
def Lit.norm : Lit → Lit
  | (.binary (.setp .ge w sg) x y, p) => (.binary (.setp .lt w sg) x y, !p)
  | l => l

/-- What the way from line `p` to line `q` says of the jump's guard. -/
def fact (p q : Nat) (b : Bk) : Option Lit := match line p with
  | (some (c, pol), .bra t) => bif Nat.beq t (p + 1) then none else (look b c).map fun u => (u, bif Nat.beq q t then pol else !pol)
  | _ => none

variable {e : Env Nat Loc} {ρ ρ' : Valuation} {b : Bk} {s s' : State} {r : StepOut Loc} {p : Nat}

theorem Lit.norm_holds {l : Lit} : l.norm.Holds ρ ↔ l.Holds ρ := by
  unfold Lit.norm
  split
  · rename_i w sg x y p
    have h : (Term.eval ρ (.binary (.setp .lt w sg) x y) ≠ 0) ↔ ¬ Term.eval ρ (.binary (.setp .ge w sg) x y) ≠ 0 := by
      have a (c : Cmp) : Term.eval ρ (.binary (.setp c w sg) x y) = if Cmp.on c w sg (x.eval ρ) (y.eval ρ) = true then 1 else 0 := rfl
      rw [a, a]
      simp only [Cmp.on, Cmp.test]
      split <;> split <;> simp_all <;> omega
    simp only [Lit.Holds]
    by_cases h' : Term.eval ρ (.binary (.setp .ge w sg) x y) ≠ 0
    · rw [decide_eq_true h', decide_eq_false (h.not.2 (not_not.2 h'))]; cases p <;> simp
    · rw [decide_eq_false h', decide_eq_true (h.2 h')]; cases p <;> simp
  · rfl

/-! ## A line and the registers that it does not write -/

theorem line_ok (hok : lineOk p b = true) : (∀ a ∈ Guard.srcs (line p).1 ++ (line p).2.srcs, (rd b a).isSome) ∧ formed b (line p).2 = true := by
  unfold lineOk at hok
  generalize line p = l at hok ⊢; obtain ⟨g, i⟩ := l
  simp only [Bool.and_eq_true] at hok
  exact ⟨List.all_eq_true.1 hok.1.1.1, hok.1.1.2⟩

/-- **A line changes no register but those it writes**. -/
theorem line_frame (hw : ρ 4 = e.window) (hs : e.window < 2 ^ 32) (hc : e.code[s.pc]? = some (line s.pc)) (h : Has ρ b s) (hok : lineOk s.pc b = true) (hv : Next e s r s') :
    ∀ x ∉ Instr.dsts (line s.pc).2, s'.regs x = s.regs x := by
  obtain ⟨h1, hfm⟩ := line_ok hok
  generalize line s.pc = l at hc h1 hfm ⊢
  obtain ⟨g, i⟩ := l
  have hset : ∀ a ∈ Guard.srcs g ++ i.srcs, (s.val e a).isSome := reads hw hs h (List.all_eq_true.2 h1)
  rcases hv with hv | hv
  · unfold Valid at hv; rw [hc] at hv
    obtain ⟨told, pick, hst⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨g0, hg0, hst⟩ := hst
    cases g0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      exact fun _ _ => rfl
    | true =>
      have ht : Took e s i r s' := ⟨told, pick, by simpa using hst⟩
      by_cases hp : plain i = true
      · exact (took_frame hfm hp ht).2
      · obtain ⟨told, pick, hst⟩ := ht
        cases i <;> simp [plain] at hp <;> cases hst <;> exact fun _ _ => rfl
  · obtain ⟨-, -, hr⟩ := hv.of_set hc hset
    exact fun x hx => by have := hr x; rwa [ite_eq_right hx] at this

theorem evolve_none {x : Nat} (hok : lineOk p b = true) (h : look (evolve p b) x = none) : x ∉ Instr.dsts (line p).2 ∧ look b x = none := by
  have hT : look (told p (Instr.dsts (line p).2) ++ b) x = none → x ∉ Instr.dsts (line p).2 ∧ look b x = none := fun h => by
    rw [look_append, Option.or_eq_none_iff] at h
    exact ⟨told_none h.1, h.2⟩
  obtain ⟨h1, -⟩ := line_ok hok
  unfold evolve at h
  generalize line p = l at h h1 hT ⊢
  split at h
  · rename_i o d xs
    obtain ⟨ts, hts⟩ := reads_ts (b := b) (as := xs) fun a ha => h1 a (List.mem_append_right _ (by simpa [Instr.srcs] using ha))
    rw [hts] at h; simp only [look_cons] at h
    split at h
    · cases h
    · rename_i hd; exact ⟨by simpa [Instr.dsts] using fun h => hd h.symm, h⟩
  · rename_i w ds a
    obtain ⟨t, hts⟩ := Option.isSome_iff_exists.1 (h1 a (List.mem_append_right _ (by simp [Instr.srcs])))
    rw [hts] at h; simp only [look_append, Option.or_eq_none_iff] at h
    exact ⟨by simpa [Instr.dsts] using unpack_none h.1, h.2⟩
  · exact hT h

/-- **What holds of the registers that may be unset holds past a line**. -/
theorem HasM.line {m : May} (hm : HasM ρ b m s) (hcl : ∀ x t l, (x, t, l) ∈ m → t.avoids (ans p 0) (ans p 8) = true ∧ l.1.avoids (ans p 0) (ans p 8) = true) (hok : lineOk p b = true)
    (hf : ∀ x ∉ Instr.dsts (line p).2, s'.regs x = s.regs x) : HasM (bump p s' ρ) (evolve p b) m s' := by
  intro x t l hx hn
  obtain ⟨h1, h2⟩ := evolve_none hok hn
  obtain ⟨h3, h4⟩ := hm x t l hx h2
  have hb : ∀ v, v < ans p 0 ∨ ans p 8 ≤ v → bump p s' ρ v = ρ v := fun v hv => by simp only [bump]; rw [ite_eq_right (by omega)]
  rw [hf x h1, eval_avoids hb t (hcl x t l hx).1, Lit.Holds, eval_avoids hb l.1 (hcl x t l hx).2]
  exact ⟨h3, h4⟩

/-- **A jump's way says what its guard was**. -/
theorem fact_holds {q : Nat} {l : Lit} (hpc : s.pc = p) (hc : e.code[p]? = some (line p)) (h : Has ρ b s) (hv : Next e s r s') (hq : s'.pc = q) (hl : fact p q b = some l) : l.Holds ρ := by
  subst hpc
  unfold fact at hl
  generalize line s.pc = i at hc hl
  split at hl
  · rename_i c pol t
    cases ht : Nat.beq t (s.pc + 1) with
    | true => rw [ht] at hl; cases hl
    | false =>
      rw [ht] at hl
      simp only [Bool.cond_false, Option.map_eq_some_iff] at hl
      obtain ⟨u, hu, rfl⟩ := hl
      have hne : t ≠ s.pc + 1 := by simpa [beq_dec] using ht
      have hrc := h hu
      have hg : Guard.eval e s (some (c, pol)) = some ((u.eval ρ != 0) == pol) := by simp [Guard.eval, TState.val, hrc]
      have hst : Valid e s r s' := by
        rcases hv with hv | hv
        · exact hv
        · exfalso
          have hno := hv.noStep.2
          simp only [Valid, hc, step, hg] at hno
          cases hb : ((u.eval ρ != 0) == pol) <;> rw [hb] at hno <;> exact hno _ _ ⟨.all, .all, rfl⟩
      unfold Valid at hst; rw [hc] at hst
      obtain ⟨told, pick, hst⟩ := hst
      simp only [step, hg] at hst
      have hd : decide (u.eval ρ ≠ 0) = (u.eval ρ != 0) := by by_cases h : u.eval ρ = 0 <;> simp [h]
      simp only [Lit.Holds, hd]
      cases hb : ((u.eval ρ != 0) == pol) <;> rw [hb] at hst <;> cases hst
      · rw [show Nat.beq q t = false by rw [← hq, beq_dec]; exact decide_eq_false (Ne.symm hne)]
        revert hb; cases (u.eval ρ != 0) <;> cases pol <;> simp
      · rw [show Nat.beq q t = true by rw [← hq, beq_dec]; simp]
        simpa using hb
  · cases hl

end Lachesis.MegaMoeEightGpus
