import Proofs.Kit.Flow.Silent
import Std.Data.TreeMap.Lemmas

/-! # Symbolic registers for reduction in the kernel

The hash used by the current Flow.Bank depends on the host word size. The kernel leaves this
unspecified. Use the ordered bank of the tagged proof, with the current silent-step rules. -/
namespace Lachesis.Static
open Flow
abbrev Bank := Std.TreeMap Nat Value

def Holds (ρ : Valuation) (b : Bank) (s : TState Nat) : Prop :=
  ∀ ⦃d v⦄, b[d]? = some v → ∃ n, s.regs d = some n ∧ Fits ρ v n

def read (reduce : Term → Term) (window : Nat) (b : Bank) : Src Nat → Option Value
  | .reg d => b[d]?
  | .imm n => some (some (.lit n))
  | .shared n => some (some (.lit (window + n)))
  | .disp d w k => b[d]?.map (fun v => disp reduce v w k)

def parts (reduce : Term → Term) (b : Bank) (w : Nat) (v : Value) (ds : List Nat) : Bank :=
  ds.zipIdx.foldl (fun b (d, i) => b.insert d (part reduce v (i*w) w)) b

/-- A multi-output instruction, such as a vector load. -/
def write (b : Bank) (ds : List Nat) (vs : List Value) : Bank :=
  (ds.zip vs).foldl (fun b (d, v) => b.insert d v) b

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Bank} {s s' : TState Nat}
  {reduce : Term → Term} {v : Value} {n : Nat} {xs : List Value}

theorem Holds.adv (h : Holds ρ b s) : Holds ρ b s.adv := h

theorem Holds.set (h : Holds ρ b s) (hf : Fits ρ v n) (d : Nat) :
    Holds ρ (b.insert d v) (s.set d n) := by
  intro d' v' hd
  simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hd
  by_cases he : d = d'
  · subst d'
    simp only [ite_true, Option.some.injEq] at hd
    subst v'
    exact ⟨n, by simp [TState.set], hf⟩
  · rw [ite_eq_right he] at hd
    simpa only [TState.set, ite_eq_right (Ne.symm he)] using h hd

theorem Holds.read (h : Holds ρ b s) (hs : Sound ρ reduce) {x : Src Nat}
    (hr : read reduce e.window b x = some v) : ∃ n, s.val e x = some n ∧ Fits ρ v n := by
  cases x with
  | reg d => exact h hr
  | imm n => cases hr; exact ⟨n, rfl, fits_term.mpr rfl⟩
  | shared n => cases hr; exact ⟨e.window + n, rfl, fits_term.mpr rfl⟩
  | disp d w k =>
    obtain ⟨r, hb, rfl⟩ := Option.map_eq_some_iff.mp (show b[d]?.map (fun v => disp reduce v w k) = some v from hr)
    obtain ⟨n, hn, hv⟩ := h hb
    exact ⟨_, by simp [TState.val, hn], disp_fits hs hv _ _⟩

theorem Holds.reads (h : Holds ρ b s) (hs : Sound ρ reduce) {srcs : List (Src Nat)}
    (hr : srcs.mapM (Static.read reduce e.window b) = some xs) :
    ∃ ns, srcs.mapM (s.val e) = some ns ∧ List.Forall₂ (Fits ρ) xs ns := by
  induction srcs generalizing xs with
  | nil => cases hr; exact ⟨[], rfl, .nil⟩
  | cons x srcs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨v, hv, vs, hvs, rfl⟩ := hr
    obtain ⟨n, hn, hvn⟩ := h.read (e := e) hs hv
    obtain ⟨ns, hns, hf⟩ := ih hvs
    exact ⟨n :: ns, by simp [hn, hns], .cons hvn hf⟩

theorem Holds.parts (h : Holds ρ b s) (hs : Sound ρ reduce) (hf : Fits ρ v n) (ds : List Nat) (w : Nat) :
    Holds ρ (parts reduce b w v ds)
      (ds.zipIdx.foldl (fun t (d, i) => t.set d (n / 2 ^ (i * w) % 2 ^ w)) s) := by
  unfold Static.parts
  induction ds.zipIdx generalizing b s with
  | nil => exact h
  | cons a _ ih => exact ih (h.set (part_fits hs hf (a.2*w) w) a.1)

variable {b' : Bank}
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

/-- A client proves this for its selected symbolic results on every step that does not fail. -/
def Results (ρ : Valuation) (s s' : State) (ds : List Nat) (vs : List Value) : Prop :=
  ∀ b, Holds ρ b s → Holds ρ (write b ds vs) s'

end Lachesis.Static
