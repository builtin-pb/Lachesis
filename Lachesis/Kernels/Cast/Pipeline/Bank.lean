import Proofs.Kit.Flow.Terms

/-! # Initialized registers and symbolic evaluation of operands -/

namespace Lachesis.Pipeline
open Flow

/- Use a sorted map for the symbolic check, so insertions and lookups reduce in the kernel. -/

abbrev Regs := Std.TreeMap Nat Value

def Models (ρ : Valuation) (b : Regs) (s : TState Nat) : Prop :=
  ∀ ⦃d v⦄, b[d]? = some v → ∃ n, s.regs d = some n ∧ Fits ρ v n

def operand (reduce : Term → Term) (window : Nat) (b : Regs) : Src Nat → Option Value
  | .reg d => b[d]?
  | .imm n => some (some (.lit n))
  | .shared n => some (some (.lit (window + n)))
  | .disp d w k => b[d]?.map (fun v => disp reduce v w k)

def testGuard (b : Regs) : Guard Nat → Option Bool
  | none => some true
  | some (d, pos) => do
    let some (.lit n) ← b[d]? | none
    return (n != 0) == pos

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Regs} {s s' : TState Nat}
  {reduce : Term → Term} {v : Value} {n : Nat} {xs : List Value}

theorem Models.change (h : Models ρ b s) (he : s'.regs = s.regs) : Models ρ b s' := by
  unfold Models at *
  rwa [he]

theorem Models.adv (h : Models ρ b s) : Models ρ b s.adv := h

theorem Models.set (h : Models ρ b s) (hf : Fits ρ v n) (d : Nat) :
    Models ρ (b.insert d v) (s.set d n) := by
  intro d' v' hd
  simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hd
  by_cases he : d = d'
  · subst d'
    simp only [ite_true, Option.some.injEq] at hd
    subst v'
    exact ⟨n, by simp [TState.set], hf⟩
  · rw [ite_eq_right he] at hd
    simpa only [TState.set, ite_eq_right (Ne.symm he)] using h hd

theorem Models.operand (h : Models ρ b s) (hs : Sound ρ reduce) {x : Src Nat}
    (hr : operand reduce e.window b x = some v) : ∃ n, s.val e x = some n ∧ Fits ρ v n := by
  cases x with
  | reg d => exact h hr
  | imm n => cases hr; exact ⟨n, rfl, fits_term.mpr rfl⟩
  | shared n => cases hr; exact ⟨e.window + n, rfl, fits_term.mpr rfl⟩
  | disp d w k =>
    obtain ⟨r, hb, rfl⟩ := Option.map_eq_some_iff.mp (show b[d]?.map (fun v => disp reduce v w k) = some v from hr)
    obtain ⟨n, hn, hv⟩ := h hb
    exact ⟨_, by simp [TState.val, hn], disp_fits hs hv _ _⟩

theorem Models.reads (h : Models ρ b s) (hs : Sound ρ reduce) {srcs : List (Src Nat)}
    (hr : srcs.mapM (Pipeline.operand reduce e.window b) = some xs) :
    ∃ ns, srcs.mapM (s.val e) = some ns ∧ List.Forall₂ (Fits ρ) xs ns := by
  induction srcs generalizing xs with
  | nil => cases hr; exact ⟨[], rfl, .nil⟩
  | cons x srcs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨v, hv, vs, hvs, rfl⟩ := hr
    obtain ⟨n, hn, hvn⟩ := h.operand (e := e) hs hv
    obtain ⟨ns, hns, hf⟩ := ih hvs
    exact ⟨n :: ns, by simp [hn, hns], .cons hvn hf⟩

theorem Models.testGuard (h : Models ρ b s) (e : Env Nat L) {g : Guard Nat} {a : Bool}
    (hg : testGuard b g = some a) : g.eval e s = some a := by
  rcases g with _ | ⟨d, pos⟩
  · exact hg
  simp only [Pipeline.testGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨_ | t, hd, ha⟩ := hg
  · contradiction
  cases t <;> try contradiction
  obtain ⟨n, hn, hf⟩ := h hd
  rw [fits_term, Term.eval] at hf
  subst n
  simpa only [Guard.eval, TState.val, hn, Option.map_some, Option.pure_def] using ha

end Lachesis.Pipeline
