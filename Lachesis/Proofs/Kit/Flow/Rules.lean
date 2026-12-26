import Proofs.Kit.Flow.Plan
import Proofs.Kit.Flow.Silent

/-!
# Following a text, a line at a time

`Go … n pc m b q` says: a thread at line `pc`, with `m` warp meetings behind it and the numbers `b` in its registers, does within `n` steps what its plan says from `q`. Each kind of line has a rule that leaves the same of the next line, so that a walk through the text is one `refine` a line. Here are the rules for the lines that make no record (their guard, if any, `@p` and not `@!p`), and `Go.step`, from which a kernel makes its own rules for those that do; `Go.act` in `Kernels/MoeGemm/Rules.lean` is an example.

A rule asks for the line by `rfl` (`line pc = …`; `decode_kernel` gives the lines), for the operands by `rfl` (`vals W b as = some ns`), and for what the thread's own arithmetic gives; so a script that knows the text can write the walk.
-/

namespace Lachesis.Flow

/-- What `line` is to `e`: its first `N` lines, its thread's shared memory being at `W`. -/
structure OfText {L : Type} (e : Env Nat L) (line : Nat → Line) (N W : Nat) : Prop where
  code : ∀ {pc}, Nat.blt pc N = true → e.code[pc]? = some (line pc)
  window : e.window = W

/-- Some registers' numbers, the last written first. -/
abbrev Regs := List (Nat × Nat)

def Knows (s : State) (b : Regs) : Prop := ∀ ⦃x v⦄, b.lookup x = some v → s.regs x = some v

/-- A thread's state at line `pc`, after `m` warp meetings, as far as its registers are known; `K` is what the kernel's proof keeps of the rest (the steps at its cluster's barrier, say). -/
structure At (K : State → Prop) (s : State) (pc m : Nat) (b : Regs) : Prop where
  pc : s.pc = pc
  mt : s.meets = m
  kn : Knows s b
  rest : K { s with pc := 0, regs := fun _ => none }

/-- An operand's number. -/
def opd (W : Nat) (b : Regs) : Src Nat → Option Nat
  | .reg r => b.lookup r
  | .imm n => some n
  | .shared n => some (W + n)
  | .disp r w j => (b.lookup r).map fun v => ofInt w (v + j)

/-- The operands' numbers. -/
def vals (W : Nat) (b : Regs) : List (Src Nat) → Option (List Nat)
  | [] => some []
  | a :: as => match opd W b a, vals W b as with
    | some n, some ns => some (n :: ns)
    | _, _ => none

variable {L Q T : Type} {e : Env Nat L} {line : Nat → Line} {N W : Nat} {s : State} {b b' : Regs} {K : State → Prop}

theorem Knows.add (h : Knows s b) (x v : Nat) : Knows (s.set x v) ((x, v) :: b) := by
  intro a n ha
  by_cases he : a = x
  · simpa [List.lookup_cons, TState.set, he] using ha
  simp only [TState.set, he, ↓reduceIte]
  exact h (by simpa [List.lookup_cons, show (a == x) = false by simpa] using ha)

theorem Knows.opd (h : OfText e line N W) (hs : Knows s b) {a : Src Nat} {v : Nat} (he : opd W b a = some v) : s.val e a = some v := by
  cases a with
  | reg => exact hs he
  | imm => exact he
  | shared => change some (e.window + _) = _; rw [h.window]; exact he
  | disp r w j =>
    cases hr : b.lookup r with
    | none => simp [Flow.opd, hr] at he
    | some n => simpa [Flow.opd, hr, TState.val, hs hr] using he

theorem Knows.opds (h : OfText e line N W) (hs : Knows s b) : ∀ {as : List (Src Nat)} {ns : List Nat}, vals W b as = some ns → as.mapM (s.val e) = some ns
  | [], _, he => he
  | a :: as, ns, he => by
    unfold vals at he
    split at he
    · rename_i n xs hn hx
      cases he
      simp [hs.opd h hn, Knows.opds h hs hx]
    · cases he

/-- `b` holds what `b'` does: each by `rfl`. -/
def Keeps (b b' : Regs) : Prop := b'.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True

theorem Keeps.lookup : ∀ {b' : Regs}, Keeps b b' → ∀ {x v}, b'.lookup x = some v → b.lookup x = some v
  | (y, u) :: b', h, x, v, hx => by
    rw [List.lookup_cons] at hx
    split at hx
    · rename_i e; cases hx; rw [beq_iff_eq.1 e]; exact h.1
    · exact Keeps.lookup (b' := b') h.2 hx

section
variable {pc m : Nat}
theorem At.next (h : At K s pc m b) : At K s.adv (pc + 1) m b := ⟨congrArg (· + 1) h.pc, h.mt, h.kn, h.rest⟩
theorem At.set (h : At K s pc m b) (x v : Nat) : At K (s.set x v) pc m ((x, v) :: b) := ⟨h.pc, h.mt, h.kn.add x v, h.rest⟩

theorem At.fetch (hs : At K s pc m b) (h : OfText e line N W) {l : Line} (hp : Nat.blt pc N = true) (hc : line pc = l) : e.code[s.pc]? = some l := by
  rw [hs.pc, ← hc]; exact h.code hp

theorem At.guard (hs : At K s pc m b) {r v : Nat} (hv : b.lookup r = some v) : Guard.eval e s (some (r, true)) = some (v != 0) := by
  simp [Guard.eval, TState.val, hs.kn hv]
end

theorem Exited.stuck (h : Exited e s) (r : StepOut L) (z : State) : ¬Valid e s r z := fun hv => by
  unfold Valid at hv; rw [show e.code[s.pc]? = none from h] at hv; exact hv

/-- From line `pc`, after `m` meetings and with the registers `b`, the thread does within `n` steps what `P` says from `q`. -/
def Go (e : Env Nat L) (Ok : State → StepOut L → Prop) (P : Plan L Q T) (K : State → Prop) (n pc m : Nat) (b : Regs) (q : Q) : Prop :=
  ∀ s, At K s pc m b → Sim e Ok P n s q

variable {Ok : State → StepOut L → Prop} {P : Plan L Q T} {n pc m : Nat} {q q' : Q} {g : Guard Nat} {i : Instr Nat}

theorem Go.mono {n' : Nat} (h : Go e Ok P K n pc m b q) (hn : n ≤ n') : Go e Ok P K n' pc m b q := fun s hs => (h s hs).mono hn

/-- Keep some registers. -/
theorem Go.sel (hb : Keeps b b') (h : Go e Ok P K n pc m b' q) : Go e Ok P K n pc m b q := fun s hs =>
  h s ⟨hs.pc, hs.mt, fun _ _ hx => hs.kn (hb.lookup hx), hs.rest⟩

/-- The plan goes on without a record. -/
theorem Go.leave (hq : P.skips q q') (h : Go e Ok P K n pc m b q') : Go e Ok P K (n + 1) pc m b q := fun s hs => .inr (.inl ⟨q', hq, h s hs⟩)

/-- **A line that makes a record**: the step can be made, and what it gives is as planned, or stops the plan. -/
theorem Go.step (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (none, i))
    (can : ∀ s, At K s pc m b → Can e s i)
    (did : ∀ s r z, At K s pc m b → Took e s i r z → Ok s r →
      (∃ tg q' pc' b' K', P.does m q r tg z.meets q' ∧ At K' z pc' z.meets b' ∧ Go e Ok P K' n pc' z.meets b' q') ∨ ∃ tg, P.stops m q r tg) :
    Go e Ok P K (n + 1) pc m b q := fun s hs => by
  have hl := hs.fetch h hp hc
  refine .inr (.inr ⟨(can s hs).valid hl rfl, fun r z hv ho => ?_⟩)
  rw [hs.mt]
  exact (did s r z hs (took hl rfl hv) ho).imp_left fun ⟨tg, q', _, _, _, hd, hz, cont⟩ => ⟨tg, q', hd, cont z hz⟩

/-- A line that makes no record. -/
theorem Go.silent {pc' : Nat} (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (g, i))
    (hg : ∀ s, At K s pc m b → g.eval e s = some true) (can : ∀ s, At K s pc m b → Can e s i)
    (did : ∀ s r z, At K s pc m b → Took e s i r z → r = ⟨[], []⟩ ∧ ∃ b', At K z pc' m b' ∧ Go e Ok P K n pc' m b' q) : Go e Ok P K (n + 1) pc m b q := fun s hs => by
  have hl := hs.fetch h hp hc
  refine .inr (.inr ⟨(can s hs).valid hl (hg s hs), fun r z hv _ => .inl ?_⟩)
  obtain ⟨rfl, b', hz, cont⟩ := did s r z hs (took hl (hg s hs) hv)
  exact ⟨P.idle, q, by rw [hz.mt, hs.mt]; exact P.idles m q, cont z hz⟩

/-- A line whose guard does not hold. -/
theorem Go.skip (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (g, i))
    (hg : ∀ s, At K s pc m b → g.eval e s = some false) (cont : Go e Ok P K n (pc + 1) m b q) : Go e Ok P K (n + 1) pc m b q := fun s hs => by
  obtain ⟨can, after⟩ := Flow.skip (hs.fetch h hp hc) (hg s hs)
  refine .inr (.inr ⟨⟨_, _, can⟩, fun r z hv _ => .inl ?_⟩)
  obtain ⟨rfl, rfl⟩ := after r z hv
  exact ⟨P.idle, q, P.idles _ q, cont _ hs.next⟩

/-! ## Arithmetic -/

section
variable {o : AluOp} {x r w v : Nat} {as : List (Src Nat)} {ns : List Nat}

theorem gives_apply (hu : o.unspec ns = none) : o.gives ns v ↔ v = o.apply ns := by unfold AluOp.gives; rw [hu]; exact beq_iff_eq

theorem alu_can (h : OfText e line N W) (hs : At K s pc m b) (hv : vals W b as = some ns) (hl : as.length = o.arity) (hg : o.gives ns v) : Can e s (.alu o x as) :=
  ⟨.all, .all v, ⟨[], []⟩, (s.set x v).adv, by simp [Instr.step, hs.kn.opds h hv, hl, guard, hg]⟩

theorem alu_did (h : OfText e line N W) (hs : At K s pc m b) (hv : vals W b as = some ns) (hl : as.length = o.arity) {r z} (ht : Took e s (.alu o x as) r z) :
    r = ⟨[], []⟩ ∧ ∃ v, o.gives ns v ∧ At K z (pc + 1) m ((x, v) :: b) := by
  obtain ⟨_, c, hc⟩ := ht
  simp only [Instr.step, hs.kn.opds h hv, hl, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨_, hg, rfl, rfl⟩ := hc
  exact ⟨rfl, _, hg, (hs.set x _).next⟩

/-- A line whose result the model leaves open, or of which nothing need be known. -/
theorem Go.any (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (none, .alu o x as)) (hs : vals W b as = some ns) (hl : as.length = o.arity) (he : ∃ v, o.gives ns v)
    (cont : ∀ v, o.gives ns v → Go e Ok P K n (pc + 1) m ((x, v) :: b) q) : Go e Ok P K (n + 1) pc m b q :=
  .silent (pc' := pc + 1) h hp hc (fun _ _ => rfl) (fun _ ha => alu_can h ha hs hl he.choose_spec) fun _ _ _ ha ht =>
    let ⟨e1, v, hv, hz⟩ := alu_did h ha hs hl ht
    ⟨e1, _, hz, cont v hv⟩

theorem Go.alu (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (none, .alu o x as)) (hs : vals W b as = some ns) (hl : as.length = o.arity) (hu : o.unspec ns = none) (hw : o.apply ns = w)
    (cont : Go e Ok P K n (pc + 1) m ((x, w) :: b) q) : Go e Ok P K (n + 1) pc m b q :=
  .any h hp hc hs hl ⟨w, (gives_apply hu).2 hw.symm⟩ fun v hv => by rw [(gives_apply hu).1 hv, hw]; exact cont

theorem Go.aluYes (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (some (r, true), .alu o x as)) (hr : b.lookup r = some w) (hs : vals W b as = some ns) (hl : as.length = o.arity)
    (hu : o.unspec ns = none) (hv : o.apply ns = v) (hw : w ≠ 0) (cont : Go e Ok P K n (pc + 1) m ((x, v) :: b) q) : Go e Ok P K (n + 1) pc m b q :=
  .silent (pc' := pc + 1) h hp hc (fun s ha => by rw [ha.guard hr]; simp [hw]) (fun _ ha => alu_can h ha hs hl ((gives_apply hu).2 hv.symm)) fun _ _ _ ha ht => by
    obtain ⟨e1, u, hg, hz⟩ := alu_did h ha hs hl ht
    rw [(gives_apply hu).1 hg, hv] at hz
    exact ⟨e1, _, hz, cont⟩

theorem Go.aluNo (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (some (r, true), .alu o x as)) (hr : b.lookup r = some w) (hw : w = 0)
    (cont : Go e Ok P K n (pc + 1) m b q) : Go e Ok P K (n + 1) pc m b q := .skip h hp hc (fun s hs => by rw [hs.guard hr, hw]; rfl) cont

theorem Go.aluIf (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (some (r, true), .alu o x as)) (hr : b.lookup r = some w) (hs : vals W b as = some ns) (hl : as.length = o.arity)
    (hu : o.unspec ns = none) (hv : o.apply ns = v) (yes : w ≠ 0 → Go e Ok P K n (pc + 1) m ((x, v) :: b) q) (no : w = 0 → Go e Ok P K n (pc + 1) m b q) : Go e Ok P K (n + 1) pc m b q :=
  if hw : w = 0 then .aluNo h hp hc hr hw (no hw) else .aluYes h hp hc hr hs hl hu hv hw (yes hw)

theorem Go.unpack {y : Nat} {a : Src Nat} (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (none, .unpack 32 [x, y] a)) (ha : opd W b a = some v)
    (cont : Go e Ok P K n (pc + 1) m ((y, bits v 32 32) :: (x, bits v 0 32) :: b) q) : Go e Ok P K (n + 1) pc m b q := by
  refine .silent (pc' := pc + 1) h hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, ⟨[], []⟩, ((s.set x (bits v 0 32)).set y (bits v 32 32)).adv, by rw [Instr.step, hs.kn.opd h ha]; rfl⟩) fun s r z hs ⟨_, _, hc⟩ => ?_
  rw [Instr.step, hs.kn.opd h ha] at hc; cases hc
  exact ⟨rfl, _, ((hs.set _ _).set _ _).next, cont⟩
end

/-! ## Branches -/

section
variable {r w j : Nat}

theorem Go.jump (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (none, .bra j)) (cont : Go e Ok P K n j m b q) : Go e Ok P K (n + 1) pc m b q := by
  refine .silent (pc' := j) h hp hc (fun _ _ => rfl) (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z ha ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨rfl, b, ⟨rfl, ha.mt, ha.kn, ha.rest⟩, cont⟩

theorem Go.taken (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (some (r, true), .bra j)) (hr : b.lookup r = some w) (hw : w ≠ 0) (yes : Go e Ok P K n j m b q) : Go e Ok P K (n + 1) pc m b q := by
  refine .silent (pc' := j) h hp hc (fun s ha => by rw [ha.guard hr]; simp [hw]) (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z ha ⟨_, _, hc⟩ => ?_
  cases hc
  exact ⟨rfl, b, ⟨rfl, ha.mt, ha.kn, ha.rest⟩, yes⟩

theorem Go.past (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (some (r, true), .bra j)) (hr : b.lookup r = some w) (hw : w = 0) (no : Go e Ok P K n (pc + 1) m b q) : Go e Ok P K (n + 1) pc m b q :=
  .skip h hp hc (fun s hs => by rw [hs.guard hr, hw]; rfl) no

theorem Go.bra (h : OfText e line N W) (hp : Nat.blt pc N = true) (hc : line pc = (some (r, true), .bra j)) (hr : b.lookup r = some w)
    (yes : w ≠ 0 → Go e Ok P K n j m b q) (no : w = 0 → Go e Ok P K n (pc + 1) m b q) : Go e Ok P K (n + 1) pc m b q :=
  if hw : w = 0 then .past h hp hc hr hw (no hw) else .taken h hp hc hr hw (yes hw)
end

end Lachesis.Flow
