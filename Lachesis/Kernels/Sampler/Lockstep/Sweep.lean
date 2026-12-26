import Kernels.Sampler.Lockstep.Machine
import Proofs.Kit.Warp.LaneStep

/-!
# Sweeping a stretch of code

Where every branch goes forward, a CTA runs lines `b` to `e` by ticking each once, in order; a line nobody stands at is
passed over. `Wins.sweep` turns such a stretch into one step of the proof that the CTA wins: the client shows each tick
sound and that the CTA wins from the stretch's end, knowing the whole run up to there (`Sweep`).

Where a thread is follows from the branches it took: `next`, `taken` and `fell` move it over a line, `join` over any
code that leaves forward to a common end, and `skip` says who runs the body of `@p bra L; …; L:`. The facts of the code
these need (`Table`: its lines by number, its branches, the lines writing each register) are checked once by reduction, so
each use reduces a few comparisons.
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Flow Warp

/-- Where a line sends a thread instead of to the next line; `n` is the code's end. -/
def targets (n : Nat) : Instr Nat → List Nat
  | .bra t => [t]
  | .brx _ ts => ts
  | .exit => [n]
  | _ => []

/-- Whether an instruction is a barrier, the only line at which the machine's memory changes. -/
def ends : Instr Nat → Bool
  | .bar .. => true
  | _ => false

/-- Whether an instruction writes memory. -/
def stores : Instr Nat → Bool
  | .st .. | .atom .. => true
  | _ => false

/-- No number twice. -/
def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.any (Nat.beq x) && distinct xs

/-- What a table must hold of line `p`: it is among the writers of each register it writes, none written twice, its
branches are listed, and so is it if it is a barrier or writes memory. -/
def covers (n : Nat) (defs : Nat → List Nat) (jumps : List (Nat × Nat)) (bars writers : List Nat) (l : Line) (p : Nat) : Bool :=
  (Instr.dsts l.2).all (fun x => (defs x).any (Nat.beq p)) && distinct (Instr.dsts l.2) &&
    (targets n l.2).all (fun t => jumps.any fun j => Nat.beq j.1 p && Nat.beq j.2 t) && (!ends l.2 || bars.any (Nat.beq p)) &&
    (!stores l.2 || writers.any (Nat.beq p))

/-- The kernel's shared memory is `size n` bytes of `array` from address `base`, where the host gives `n` bytes. -/
def Shared (d : KDecoded) (array : String) (align base : Nat) (size : Nat → Nat) : Prop := ∀ n c t al a, (d.vars n).locate c t .shared al a =
  if base ≤ a ∧ a < base + size n ∧ align % al = 0 ∧ (a - base) % al = 0 then some (.byte array (some (c, Option.none)) (a - base)) else Option.none

/-- One array, which the host sizes. -/
theorem Shared.hosted {d : KDecoded} {array : String} {align base size : Nat} {init : List (Fin 256)}
    (h : (d.ext, d.V.vars.filter (·.space == .shared)) = (some array, [⟨array, .shared, base, size, align, init⟩])) : Shared d array align base id := by
  obtain ⟨name, vars⟩ := Prod.mk.inj h
  intro n c t al a
  simp only [Vars.locate, KDecoded.vars_shared, vars, List.map_cons, List.map_nil, name, ite_true, List.findSome?_cons, List.findSome?_nil]
  split_ifs <;> simp_all <;> omega

/-- One array of a declared size. -/
theorem Shared.declared {d : KDecoded} {array : String} {align base size : Nat} {init : List (Fin 256)}
    (h : (d.ext, d.V.vars.filter (·.space == .shared)) = (Option.none, [⟨array, .shared, base, size, align, init⟩])) :
    Shared d array align base fun _ => size := by
  obtain ⟨name, vars⟩ := Prod.mk.inj h
  intro n c t al a
  simp only [Vars.locate, KDecoded.vars_shared, vars, List.map_cons, List.map_nil, name, List.findSome?_cons, List.findSome?_nil]
  split_ifs <;> simp_all

/-- No shared memory. -/
theorem Shared.none {d : KDecoded} (h : d.V.vars.filter (·.space == .shared) = []) {array : String} {align base : Nat} :
    Shared d array align base fun _ => 0 := by
  intro n c t al a
  simp only [Vars.locate, KDecoded.vars_shared, h, List.map_nil, List.findSome?_nil]
  rw [ite_eq_right (by omega)]

/-- **A kernel's code, for lookup**: its lines by number, the lines that write each register, its branches, each with its
target (an exit goes to the code's end), its barriers, the lines that write memory, and its shared memory, one array or none.
Every line is one the machine reads. -/
structure Table (d : KDecoded) where
  line : Nat → Option Line
  at_ : ∀ p, d.body[p]? = line p
  defs : Nat → List Nat
  jumps : List (Nat × Nat)
  bars : List Nat
  writers : List Nat
  ok : d.body.zipIdx.all (fun l => covers d.body.length defs jumps bars writers l.1 l.2) = true
  plain : Plain d
  /-- the array's name, alignment, first address, and size where the host gives `n` bytes of dynamic shared memory -/
  array : String
  align : Nat
  base : Nat
  size : Nat → Nat
  /-- an address of the array names its byte, and no other names one: `Shared.hosted`, `Shared.declared` or `Shared.none` -/
  shared : Shared d array align base size

namespace Table
variable {d : KDecoded} (T : Table d)

/-- Every branch in `[b, e)` goes forward. -/
def ahead (b e : Nat) : Bool := T.jumps.all fun j => Nat.blt j.1 b || Nat.ble e j.1 || Nat.blt j.1 j.2

/-- Every branch in `[p, q)` goes forward, to `q` at most. -/
def inner (p q : Nat) : Bool := T.jumps.all fun j => Nat.blt j.1 p || Nat.ble q j.1 || Nat.blt j.1 j.2 && Nat.ble j.2 q

/-- No line of `[p, q)` is a barrier. -/
def open_ (p q : Nat) : Bool := T.bars.all fun a => Nat.blt a p || Nat.ble q a

/-- No line of `[p, q)` writes register `x`. -/
def free (x p q : Nat) : Bool := (T.defs x).all fun a => Nat.blt a p || Nat.ble q a

variable {T}

/-- What is checked of every line holds of line `p`. -/
theorem checked {f : Line → Nat → Bool} (ok : d.body.zipIdx.all (fun l => f l.1 l.2) = true) {p : Nat} {l : Line}
    (h : T.line p = some l) : f l p = true :=
  List.all_eq_true.mp ok (l, p) (List.mk_mem_zipIdx_iff_getElem?.2 ((T.at_ p).trans h))

theorem distinct_iff {xs : List Nat} : distinct xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih => simp [distinct, ih, List.forall_mem_ne]

/-- What a table holds of line `p`, read off `covers`. -/
theorem covered {p : Nat} {l : Line} (h : T.line p = some l) : ((((∀ x ∈ Instr.dsts l.2, p ∈ T.defs x) ∧ (Instr.dsts l.2).Nodup) ∧
    ∀ t ∈ targets d.body.length l.2, (p, t) ∈ T.jumps) ∧ (ends l.2 = true → p ∈ T.bars)) ∧ (stores l.2 = true → p ∈ T.writers) := by
  have := checked T.ok h
  simpa [covers, distinct_iff, ← Bool.not_eq_true, ← imp_iff_not_or] using this

theorem writes {p x : Nat} {l : Line} (h : T.line p = some l) (hx : x ∈ Instr.dsts l.2) : p ∈ T.defs x := (covered h).1.1.1.1 x hx

theorem nodup {p : Nat} {l : Line} (h : T.line p = some l) : (Instr.dsts l.2).Nodup := (covered h).1.1.1.2

theorem jumps_mem {p t : Nat} {l : Line} (h : T.line p = some l) (ht : t ∈ targets d.body.length l.2) : (p, t) ∈ T.jumps :=
  (covered h).1.1.2 t ht

theorem bars_mem {p : Nat} {l : Line} (h : T.line p = some l) (hb : ends l.2 = true) : p ∈ T.bars := (covered h).1.2 hb

theorem writers_mem {p : Nat} {l : Line} (h : T.line p = some l) (hb : stores l.2 = true) : p ∈ T.writers := (covered h).2 hb

theorem inside {p : Nat} {l : Line} (h : T.line p = some l) : p < d.body.length := (List.getElem?_eq_some_iff.mp ((T.at_ p).trans h)).1

/-- A thread at line `p` executes it. -/
theorem site {ℓ : KLaunch} {p t : Nat} {c : Fin ℓ.nctas} {l : Line} {s : State} (h : T.line p = some l) (on : s.pc = p) :
    (ℓ.env d c t).code[s.pc]? = some l := by rw [on]; exact (T.at_ p).trans h

theorem lineOk_of {p : Nat} {l : Line} (h : T.line p = some l) : lineOk l.2 = true :=
  List.all_eq_true.mp T.plain.lines l (List.mem_of_getElem? ((T.at_ p).trans h))

theorem ahead_iff {b e : Nat} : T.ahead b e = true ↔ ∀ p t, (p, t) ∈ T.jumps → b ≤ p → p < e → p < t := by
  simp only [ahead, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Prod.forall]
  exact forall₃_congr fun _ _ _ => by omega

theorem inner_iff {p q : Nat} : T.inner p q = true ↔ ∀ a t, (a, t) ∈ T.jumps → p ≤ a → a < q → a < t ∧ t ≤ q := by
  simp only [inner, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Prod.forall]
  exact forall₃_congr fun _ _ _ => by omega

theorem free_iff {x p q : Nat} : T.free x p q = true ↔ ∀ a ∈ T.defs x, p ≤ a → q ≤ a := by
  simp only [free, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact forall₂_congr fun _ _ => by omega

theorem open_iff {p q : Nat} : T.open_ p q = true ↔ ∀ a ∈ T.bars, p ≤ a → q ≤ a := by
  simp only [open_, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact forall₂_congr fun _ _ => by omega

/-- So none of them is where the machine's memory changes. -/
theorem no_bar {p q m : Nat} (h : T.open_ p q = true) (lo : p ≤ m) (hi : m < q) : ¬BarAt d m := fun bar =>
  absurd (open_iff.mp h m (bars_mem ((T.at_ m).symm.trans bar) rfl) lo) (by omega)

theorem ahead_take {b e q : Nat} (h : T.ahead b e = true) (le : q ≤ e) : T.ahead b q = true :=
  ahead_iff.mpr fun p t m lo hi => ahead_iff.mp h p t m lo (by omega)

/-! A table is proposed by reading the code (`by_elab`), and `ok` checks it. -/

open Lean in
/-- The function giving `xs`'s entries `lo` to `lo + n - 1` at the variable `p`, as a balanced tree of comparisons. -/
def tree {A : Type} [ToExpr A] (xs : Array A) (none' : A) (p : Expr) (lo n : Nat) : Expr :=
  if n ≤ 1 then toExpr (xs.getD lo none') else
  mkApp4 (mkConst ``cond [1]) (toTypeExpr A) (mkApp2 (mkConst ``Nat.ble) (toExpr (lo + n / 2)) p)
    (tree xs none' p (lo + n / 2) (n - n / 2)) (tree xs none' p lo (n / 2))
termination_by n

open Lean Meta in
/-- `Table.defs`, proposed. -/
def quoteDefs (code : List Line) : MetaM Expr := do
  let writers := code.zipIdx.flatMap fun l => (Instr.dsts l.1.2).map (·, l.2)
  let size := writers.foldl (fun n w => max n (w.1 + 1)) 0
  let defs := writers.foldl (fun a w => a.modify w.1 (· ++ [w.2])) (Array.replicate size [])
  withLocalDeclD `p (mkConst ``Nat) fun p => mkLambdaFVars #[p] (tree defs [] p 0 size)

/-- `Table.jumps`, proposed. -/
def readJumps (code : List Line) : List (Nat × Nat) :=
  code.zipIdx.flatMap fun l => (targets code.length l.1.2).map (l.2, ·)

/-- `Table.bars` and `Table.writers`, proposed. -/
def readLines (code : List Line) (f : Instr Nat → Bool) : List Nat := (code.zipIdx.filter fun l => f l.1.2).map (·.2)

end Table

/-- **A launch the machine's equations read**: each CTA alone in its cluster, of whole warps, its array in the window. -/
structure Flat {d : KDecoded} (T : Table d) (ℓ : KLaunch) : Prop where
  one : ℓ.cluster = (1, 1, 1)
  warps : ℓ.nthreads % 32 = 0
  room : T.base + T.size ℓ.dyn ≤ PTX.ctaSharedWindow

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {b e p q : Nat} {u : Fin ℓ.nthreads}

/-- The number in thread `u`'s register `x`, 0 where it has none. -/
def V {N : Nat} (C : Cfg N) (u : Fin N) (x : Nat) : Nat := ((C.st u).regs x).getD 0

/-- Thread `u` stands at line `p` when the sweep reaches it. -/
def On {N : Nat} (C : Nat → Cfg N) (p : Nat) (u : Fin N) : Prop := ((C p).st u).pc = p

/-- The guard lets thread `u` execute its line. -/
def Act {N : Nat} (C : Cfg N) (u : Fin N) : Guard Nat → Prop
  | none => True
  | some (x, pos) => (V C u x ≠ 0) ↔ pos = true

@[simp] theorem act_none {N : Nat} {C : Cfg N} {u : Fin N} : Act C u none ↔ True := Iff.rfl
@[simp] theorem act_pos {N : Nat} {C : Cfg N} {u : Fin N} {x : Nat} : Act C u (some (x, true)) ↔ V C u x ≠ 0 := by simp [Act]
@[simp] theorem act_neg {N : Nat} {C : Cfg N} {u : Fin N} {x : Nat} : Act C u (some (x, false)) ↔ V C u x = 0 := by simp [Act]

theorem act_iff {N : Nat} {C : Cfg N} {u : Fin N} {env : Env Nat Loc} {g : Guard Nat} {a : Bool} (h : g.eval env (C.st u) = some a) :
    a = true ↔ Act C u g := by
  rcases g with _ | ⟨x, pos⟩
  · cases h; simp
  simp only [Guard.eval, TState.val] at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  cases pos <;> simp [Act, V, hv]

variable (T c) in
/-- **The run of lines `b` to `e`**: `C p` is the CTA before line `p`, which every thread there executes, as is sound
(`Can`); where nobody is there, nothing changes. All threads start at `b` or beyond, and no branch goes back. -/
structure Sweep (b e : Nat) (C : Nat → Cfg ℓ.nthreads) (r : Nat → Fin ℓ.nthreads → StepOut Loc) : Prop where
  tick : ∀ p, b ≤ p → p < e → (∃ u, On C p u) → Tick d c p (C p) (C (p + 1)) (r p)
  can : ∀ p, b ≤ p → p < e → (∃ u, On C p u) → Can d c p (C p)
  idle : ∀ p, b ≤ p → p < e → (¬∃ u, On C p u) → C (p + 1) = C p
  start : ∀ u, b ≤ ((C b).st u).pc
  ahead : T.ahead b e = true
  flat : Flat T ℓ

/-- More ticks do no harm. -/
theorem Wins.mono {Q : Cfg ℓ.nthreads → Prop} {n m : Nat} {C : Cfg ℓ.nthreads} (h : Wins d c Q n C) (le : n ≤ m) :
    Wins d c Q m C := by
  induction h generalizing m with
  | done out q => exact .done out q
  | tick p can _ ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .tick p can fun C' r t => ih C' r t (by omega)

namespace Sweep
variable {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

theorem take (S : Sweep T c b e C r) (le : q ≤ e) : Sweep T c b q C r :=
  ⟨fun p lo hi => S.tick p lo (by omega), fun p lo hi => S.can p lo (by omega), fun p lo hi => S.idle p lo (by omega), S.start, Table.ahead_take S.ahead le, S.flat⟩

/-- **What each tick and each idle line keep** holds along the run. -/
theorem along (S : Sweep T c b e C r) {P : Nat → Prop} (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) (start : P p)
    (tick : ∀ m, p ≤ m → m < q → Tick d c m (C m) (C (m + 1)) (r m) → P m → P (m + 1))
    (idle : ∀ m, p ≤ m → C (m + 1) = C m → (∀ u, ¬On C m u) → P m → P (m + 1)) : P q := by
  induction q, pq using Nat.le_induction with
  | base => exact start
  | succ q pq ih =>
    have ih := ih (by omega) fun m h1 h2 => tick m h1 (by omega)
    by_cases on : ∃ u, On C q u
    · exact tick q pq (by omega) (S.tick q (by omega) hi on) ih
    exact idle q pq (S.idle q (by omega) hi on) (not_exists.mp on) ih

/-- A thread elsewhere does not move. -/
theorem stay (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (off : ¬On C p u) : (C (p + 1)).st u = (C p).st u := by
  by_cases h : ∃ v, On C p v
  · exact (S.tick p lo hi h).still u off
  rw [S.idle p lo hi h]

/-- Threads of one warp meet at one line. -/
theorem together (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {l : Line} (line : T.line p = some l)
    (meets : l.2.mask.isSome) {v : Fin ℓ.nthreads} (same : u.val / 32 = v.val / 32) : On C p v :=
  ((S.can p lo hi ⟨u, on⟩).warp l.1 l.2 ((T.at_ p).trans line) meets).2 u v same on

/-- A thread at the line executes it. -/
theorem step (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) :
    Valid (ℓ.env d c u) ((C p).st u) (r p u) ((C (p + 1)).st u) ∧ Fits d c (C p) u (r p u) ∧
      (r p u).fails = false :=
  (S.tick p lo hi ⟨u, on⟩).moved u on

/-- Where a line's step leaves the thread. -/
theorem goes (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) :
    ∃ l, T.line p = some l ∧ nextPc (ℓ.env d c u) ((C p).st u) l.1 l.2 = some ((C (p + 1)).st u).pc ∧
      ∀ x, x ∉ Instr.dsts l.2 → ((C (p + 1)).st u).regs x = ((C p).st u).regs x := by
  obtain ⟨v, -, ok⟩ := S.step lo hi on
  obtain ⟨g, i, site, F⟩ := stepFacts v
  have site : d.body[((C p).st u).pc]? = some (g, i) := site
  rw [on, T.at_] at site
  exact ⟨_, site, F.pc ok, F.regs⟩

theorem next_or {env : Env Nat Loc} {s : TState Nat} {l : Line} {q : Nat} (h : nextPc env s l.1 l.2 = some q) :
    q = s.pc + 1 ∨ q ∈ targets env.code.length l.2 := by
  obtain ⟨g, i⟩ := l
  unfold nextPc at h
  cases hg : g.eval env s with
  | none => simp [hg] at h
  | some a =>
    cases a <;> cases i <;> simp_all [targets, Option.bind_eq_some_iff]
    obtain ⟨_, -, h⟩ := h
    exact .inr (List.mem_of_getElem? h)

/-- No thread is behind the sweep. -/
theorem behind (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p ≤ e) (u : Fin ℓ.nthreads) : p ≤ ((C p).st u).pc := by
  induction p, lo using Nat.le_induction with
  | base => exact S.start u
  | succ p lo ih =>
    have ih := ih (by omega)
    by_cases on : On C p u
    · obtain ⟨l, line, next, -⟩ := S.goes lo hi on
      rcases next_or next with h | h
      · rw [h, on]
      exact Table.ahead_iff.mp S.ahead _ _ (Table.jumps_mem line h) lo hi
    rw [S.stay lo hi on]
    exact Nat.lt_of_le_of_ne ih fun h => on h.symm

/-- A thread sent ahead waits there. -/
theorem wait (S : Sweep T c b e C r) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) (far : q ≤ ((C p).st u).pc) :
    (C q).st u = (C p).st u := by
  induction q, pq using Nat.le_induction with
  | base => rfl
  | succ q pq ih =>
    have ih := ih (by omega) (by omega)
    rw [S.stay (by omega) hi (fun on => by rw [On, ih] at on; omega), ih]

/-- **The next line**: a line that is no branch and no exit leaves the thread at the next. -/
theorem next (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {l : Line} (line : T.line p = some l)
    (plain : targets d.body.length l.2 = []) : On C (p + 1) u := by
  obtain ⟨l', line', next, -⟩ := S.goes lo hi on
  cases line.symm.trans line'
  rcases next_or next with h | h
  · rw [On, h, on]
  rw [show (ℓ.env d c u).code.length = d.body.length from rfl, plain] at h
  cases h

/-- A branch leads to its target or to the next line, as its guard says. -/
theorem branch (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {g : Guard Nat} {t : Nat}
    (line : T.line p = some (g, .bra t)) :
    (Act (C p) u g → ((C (p + 1)).st u).pc = t) ∧ (¬Act (C p) u g → On C (p + 1) u) := by
  obtain ⟨l', line', next, -⟩ := S.goes lo hi on
  cases line.symm.trans line'
  unfold nextPc at next
  cases hg : g.eval (ℓ.env d c u) ((C p).st u) with
  | none => simp [hg] at next
  | some a =>
    have act := act_iff hg
    cases a <;> simp only [hg, Option.some.injEq] at next
    · exact ⟨fun h => absurd (act.mpr h) (by decide), fun _ => by rw [On, ← next, on]⟩
    exact ⟨fun _ => next.symm, fun h => absurd (act.mp rfl) h⟩

/-- **A branch taken** leads to its target, and to no line before it. -/
theorem taken (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {g : Guard Nat} {t : Nat}
    (line : T.line p = some (g, .bra t)) (act : Act (C p) u g) :
    (t ≤ e → On C t u) ∧ ∀ q, p < q → q < t → q ≤ e → ¬On C q u := by
  have go := (S.branch lo hi on line).1 act
  have fwd := Table.ahead_iff.mp S.ahead p t (Table.jumps_mem line (by simp [targets])) lo hi
  refine ⟨fun le => ?_, fun q pq qt qe on' => ?_⟩
  · rw [On, S.wait (p := p + 1) (by omega) (by omega) le go.ge, go]
  rw [On, S.wait (p := p + 1) (by omega) (by omega) qe (by omega), go] at on'
  omega

/-- **A branch not taken** leads to the next line. -/
theorem fell (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {g : Guard Nat} {t : Nat}
    (line : T.line p = some (g, .bra t)) (act : ¬Act (C p) u g) : On C (p + 1) u := (S.branch lo hi on line).2 act

/-- A branch taken changes no register. -/
theorem leapt (S : Sweep T c b e C r) (lo : b ≤ p) (on : On C p u) {g : Guard Nat} {t : Nat} (line : T.line p = some (g, .bra t))
    (act : Act (C p) u g) (te : t ≤ e) (pt : p < t) (x : Nat) : V (C t) u x = V (C p) u x := by
  obtain ⟨l, line', -, regs⟩ := S.goes lo (by omega) on
  cases line.symm.trans line'
  rw [V, S.wait (p := p + 1) (by omega) (by omega) te ((S.branch lo (by omega) on line).1 act).ge, regs x (by simp [Instr.dsts]), V]

/-- Lines nobody is at change nothing. -/
theorem vacant (S : Sweep T c b e C r) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) (none' : ∀ m, p ≤ m → m < q → ∀ u, ¬On C m u) :
    C q = C p := by
  induction q, pq using Nat.le_induction with
  | base => rfl
  | succ q pq ih =>
    rw [S.idle q (by omega) hi fun ⟨u, on⟩ => none' q pq (by omega) u on]
    exact ih (by omega) fun m h1 h2 => none' m h1 (by omega)

/-- **Code that goes forward to `q` at most ends at `q`**, whatever was skipped on the way. -/
theorem join (S : Sweep T c b e C r) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) (within : T.inner p q = true)
    (on : On C p u) : On C q u := by
  have all : ∀ m, p ≤ m → m ≤ q → ((C m).st u).pc ≤ q := by
    intro m pm
    induction m, pm using Nat.le_induction with
    | base => intro _; rw [on]; exact pq
    | succ m pm ih =>
      intro mq
      by_cases at_ : On C m u
      · obtain ⟨l, line, next, -⟩ := S.goes (by omega) (by omega) at_
        rcases next_or next with h | h
        · rw [h, at_]; exact mq
        exact (Table.inner_iff.mp within _ _ (Table.jumps_mem line h) pm mq).2
      rw [S.stay (by omega) (by omega) at_]
      exact ih (by omega)
  exact Nat.le_antisymm (all q pq le_rfl) (S.behind (by omega) hi u)

/-- **Who runs a skipped body**: the line `q` between a branch and its target is run by the threads that fell through. -/
theorem skip (S : Sweep T c b e C r) (lo : b ≤ p) (on : On C p u) {g : Guard Nat} {t : Nat}
    (line : T.line p = some (g, .bra t)) (pq : p < q) (qt : q < t) (hi : q ≤ e) (within : T.inner (p + 1) q = true) :
    On C q u ↔ ¬Act (C p) u g := by
  refine ⟨fun on' act => (S.taken lo (by omega) on line act).2 q pq qt hi on', fun act => ?_⟩
  exact S.join (by omega) pq hi within (S.fell lo (by omega) on line act)

/-- **A register no line writes keeps its value**, and its being written. -/
theorem same (S : Sweep T c b e C r) {x : Nat} (free : T.free x p q = true) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e)
    (u : Fin ℓ.nthreads) : ((C q).st u).regs x = ((C p).st u).regs x := by
  refine S.along (P := fun m => ((C m).st u).regs x = ((C p).st u).regs x) lo pq hi rfl (fun m h1 h2 tick ih => ?_)
    fun m _ same _ ih => by rw [same]; exact ih
  refine Eq.trans ?_ ih
  by_cases on : On C m u
  · obtain ⟨l, line, -, regs⟩ := S.goes (by omega) (by omega) on
    exact regs x fun w => absurd (Table.free_iff.mp free m (Table.writes line w) h1) (by omega)
  rw [tick.still u on]

theorem kept (S : Sweep T c b e C r) {x : Nat} (free : T.free x p q = true) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e)
    (u : Fin ℓ.nthreads) : V (C q) u x = V (C p) u x := by rw [V, S.same free lo pq hi, V]

/-- Memory is as the last barrier left it. -/
theorem mem (S : Sweep T c b e C r) (none' : T.open_ p q = true) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) :
    (C q).mem = (C p).mem := by
  refine S.along (P := fun m => (C m).mem = (C p).mem) lo pq hi rfl (fun m h1 h2 tick ih => ?_)
    fun m _ same _ ih => by rw [same]; exact ih
  have := tick.mem
  rw [ite_eq_right (Table.no_bar none' h1 h2)] at this
  exact this.trans ih

end Sweep

/-- **The sweep rule.** Where no branch in `[b, e)` goes back, the CTA wins from the stretch's start if each tick is
sound, given the run before it, and it wins from every end the run may reach. -/
theorem Wins.sweep {Q : Cfg ℓ.nthreads → Prop} {n : Nat} {C0 : Cfg ℓ.nthreads} (T : Table d) (flat : Flat T ℓ) (le : b ≤ e)
    (ahead : T.ahead b e = true) (start : ∀ u, b ≤ (C0.st u).pc)
    (can : ∀ C r p, C b = C0 → b ≤ p → Sweep T c b p C r → p < e → (∃ u, On C p u) → Can d c p (C p))
    (rest : ∀ C r, C b = C0 → Sweep T c b e C r → Wins d c Q n (C e)) : Wins d c Q (n + (e - b)) C0 := by
  suffices ∀ k q, q + k = e → b ≤ q → ∀ C r, C b = C0 → Sweep T c b q C r → Wins d c Q (n + k) (C q) by
    exact this (e - b) b (by omega) le_rfl (fun _ => C0) (fun _ _ => ⟨[], []⟩) rfl
      ⟨fun p _ _ => by omega, fun p _ _ => by omega, fun p _ _ => by omega, start, Table.ahead_take ahead le, flat⟩
  intro k
  induction k with
  | zero => rintro q rfl lo C r h0 S; exact rest C r h0 S
  | succ k ih =>
    intro q hq lo C r h0 S
    have grow : ∀ C' r', ((∃ u, On C q u) → Tick d c q (C q) C' r') → ((¬∃ u, On C q u) → C' = C q) → Wins d c Q (n + k) C' := by
      intro C' r' tick idle
      let C2 := Function.update C (q + 1) C'
      have old : ∀ p, p ≤ q → C2 p = C p := fun p h => Function.update_of_ne (by omega) _ _
      have new : C2 (q + 1) = C' := Function.update_self ..
      have onto : ∀ p, p ≤ q → ∀ u, On C2 p u ↔ On C p u := fun p h u => by rw [On, old p h, On]
      rw [← new]
      refine ih (q + 1) (by omega) (by omega) C2 (Function.update r q r') ((old b lo).trans h0) ⟨?_, ?_, ?_, ?_, Table.ahead_take ahead (by omega), flat⟩
      · intro p lo' hi' on
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
        · rw [old p (by omega), old (p + 1) (by omega), Function.update_of_ne (by omega)]
          exact S.tick p lo' h (by simpa only [onto p (by omega)] using on)
        rw [old p le_rfl, new, Function.update_self]
        exact tick (by simpa only [onto p le_rfl] using on)
      · intro p lo' hi' on
        rw [old p (by omega)]
        have on' : ∃ u, On C p u := by simpa only [onto p (by omega)] using on
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
        · exact S.can p lo' h on'
        exact can C r p h0 lo' S (by omega) on'
      · intro p lo' hi' off
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
        · rw [old p (by omega), old (p + 1) (by omega)]
          exact S.idle p lo' h (by simpa only [onto p (by omega)] using off)
        rw [old p le_rfl, new]
        exact idle (by simpa only [onto p le_rfl] using off)
      · rw [old b lo]; exact S.start
    by_cases on : ∃ u, On C q u
    · exact .tick q (can C r q h0 lo S (by omega) on) fun C' r' t => grow C' r' (fun _ => t) (absurd on)
    exact (grow (C q) (r q) (fun h => absurd h on) fun _ => rfl).mono (by omega)

#print axioms Wins.sweep
#print axioms Sweep.skip
#print axioms Sweep.kept
end Lachesis.Lockstep
