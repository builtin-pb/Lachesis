import Proofs.Kit.Flow.Bank
import Proofs.Kit.ApproxTotal

/-!
# Instructions emitting no events

The local proof on an instruction has two directions. A model step exists at every covered input, and every model step preserves the register annotation.
-/

namespace Lachesis.Flow

abbrev Line := Guard Nat × Instr Nat
abbrev State := TState Nat

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b b' : Bank} {s s' : State} {r : StepOut L}
  {reduce : Term → Term} {i : Instr Nat} {pc : Nat} {g : Guard Nat}

def silent (reduce : Term → Term) (window pc : Nat) (b : Bank) : Instr Nat → Option (Nat × Bank)
  | .alu o d srcs => do
    guard (srcs.length = o.arity ∧ o.standard)
    let xs ← srcs.mapM (read reduce window b)
    return (pc+1, b.insert d (compute reduce o xs))
  | .approx g _ d srcs => do
    guard (srcs.length = g.arity)
    let _ ← srcs.mapM (read reduce window b)
    return (pc+1, b.insert d none)
  | .unpack w ds a => do
    let v ← read reduce window b a
    return (pc+1, parts reduce b w v ds)
  | .bra t => some (t,b)
  | _ => none

/-- The instruction itself has a step. -/
def Can (e : Env Nat L) (s : State) (i : Instr Nat) : Prop := ∃ told pick r s', Instr.step e s told pick i = some (r,s')

/-- The relation on a step of an active instruction, before introducing the guard and code lookup. -/
def Took (e : Env Nat L) (s : State) (i : Instr Nat) (r : StepOut L) (s' : State) : Prop :=
  ∃ told pick, Instr.step e s told pick i = some (r,s')

theorem silent_ok (hs : Sound ρ reduce) (h : Holds ρ b s) (he : silent reduce e.window s.pc b i = some (pc,b')) :
    Can e s i ∧ ∀ r s', Took e s i r s' →
      r = ⟨[], []⟩ ∧ s'.pc = pc ∧ Holds ρ b' s' := by
  cases i <;> try contradiction
  case alu o d srcs =>
    simp only [silent, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨⟩, hguard, xs, hx, rfl, rfl⟩ := he
    obtain ⟨hlen,hstd⟩ := (Option.guard_eq_some' _).mp hguard
    obtain ⟨ns, hn, hf⟩ := h.reads (e := e) hs hx
    obtain ⟨y, hy⟩ := o.gives_total hstd ns
    refine ⟨⟨.all, .all y, ⟨[], []⟩, (s.set d y).adv, by simp [Instr.step, hn, hlen, hy, guard]⟩, ?_⟩
    rintro r s' ⟨_,_,hst⟩
    simp [Instr.step, hn, hlen, Option.guard_eq_some', Option.bind_eq_some_iff] at hst
    obtain ⟨hg, rfl, rfl⟩ := hst
    exact ⟨rfl, rfl, (h.set (calc_fits hs hf hg) d).adv⟩
  case approx g ftz d srcs =>
    simp only [silent, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨⟩, hguard, xs, hx, rfl, rfl⟩ := he
    obtain hlen := (Option.guard_eq_some' _).mp hguard
    obtain ⟨ns, hn, _⟩ := h.reads (e := e) hs hx
    refine ⟨⟨.all, { num := fun _ => 0, approx := fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩ },
      ⟨[], []⟩, _, by simp [Instr.step, hn, hlen, guard]; rfl⟩, ?_⟩
    rintro r s' ⟨_,_,hst⟩
    simp [Instr.step, hn, hlen, guard, Option.bind_eq_some_iff] at hst
    obtain ⟨m, _, rfl, rfl⟩ := hst
    exact ⟨rfl, rfl, (h.set (fits_unknown _ m) d).adv⟩
  case unpack w ds a =>
    simp only [silent, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨v, hv, rfl, rfl⟩ := he
    obtain ⟨n, hn, hf⟩ := h.read (e := e) hs hv
    have H := h.parts hs hf ds w
    refine ⟨?_, ?_⟩
    · refine ⟨.all, .all, ⟨[], []⟩, (ds.zipIdx.foldl (fun t (d, i) => t.set d (n / 2 ^ (i*w) % 2 ^ w)) s).adv, ?_⟩
      simp [Instr.step, hn, bits]
    · rintro r s' ⟨_,_,hst⟩
      simp [Instr.step, hn, bits] at hst
      obtain ⟨rfl,rfl⟩ := hst
      refine ⟨rfl, ?_, H.adv⟩
      clear H h hn
      induction ds.zipIdx generalizing s with
      | nil => rfl
      | cons a _ ih => exact @ih (s.set a.1 (n / 2 ^ (a.2*w) % 2 ^ w))
  case bra t =>
    cases he
    refine ⟨⟨.all, .all, _, _, rfl⟩, ?_⟩
    rintro r s' ⟨_,_,hst⟩
    cases hst
    exact ⟨rfl, rfl, h⟩

theorem Can.valid (hc : e.code[s.pc]? = some (g,i)) (hg : g.eval e s = some true) (h : Can e s i) : ∃ r s', Valid e s r s' := by
  obtain ⟨told,pick,r,s',h⟩ := h
  refine ⟨r,s',?_⟩
  unfold Valid
  rw [hc]
  exact ⟨told, pick, by simp [step, hg, h]⟩

theorem took (hc : e.code[s.pc]? = some (g,i)) (hg : g.eval e s = some true) (h : Valid e s r s') : Took e s i r s' := by
  unfold Valid at h
  rw [hc] at h
  simpa [Took, step, hg] using h

theorem skip (hc : e.code[s.pc]? = some (g,i)) (hg : g.eval e s = some false) :
    Valid e s ⟨[], []⟩ s.adv ∧ ∀ r s', Valid e s r s' → r = ⟨[], []⟩ ∧ s' = s.adv := by
  constructor
  · unfold Valid
    rw [hc]
    exact ⟨.all, .all, by simp [step, hg]⟩
  · intro r s' h
    unfold Valid at h
    rw [hc] at h
    obtain ⟨_,_,h⟩ := h
    simpa [step, hg] using h.symm

end Lachesis.Flow
