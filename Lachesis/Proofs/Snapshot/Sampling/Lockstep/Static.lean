import Proofs.Snapshot.Sampling.Lockstep.Memory
import Proofs.Kit.AluTotal
import Proofs.Kit.ApproxTotal

/-!
# What the code alone tells of the machine's premises

`Can` asks of a tick that every thread at the line has a step, that accesses do not clash, and that collectives and
barriers find everyone. For most lines the code settles it:

* **every register a line reads is written** (`Written`): one forward pass gives each line the registers written on every
  way to it, checked line by line, so a computation or a branch always steps (`can_quiet`);
* for a load, a store, an atomic, a collective or the barrier, `Can` comes down to the few facts of the line itself.
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Project Flow Warp

/-! ## Registers written before every line -/

/-- The operands an instruction reads. -/
def operands : Instr Nat → List (Src Nat)
  | .alu _ _ xs | .approx _ _ _ xs => xs
  | .unpack _ _ a | .ld _ _ _ _ a => [a]
  | .st _ _ _ a xs | .atom _ _ _ _ _ a xs => a :: xs
  | .shfl _ _ _ a b c m => [a, b, c, m]
  | .redux _ _ _ a m => [a, m]
  | _ => []

/-- The register an operand reads is among `known`, a set as the bits of a number. -/
def Src.known (known : Nat) : Src Nat → Bool
  | .reg x | .disp x .. => known.testBit x
  | _ => true

/-- Registers as the bits of a number. -/
def bitsOf : List Nat → Nat
  | [] => 0
  | x :: xs => 1 <<< x ||| bitsOf xs

theorem testBit_bitsOf {xs : List Nat} {x : Nat} : (bitsOf xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [bitsOf]
  | cons a xs ih =>
    rw [bitsOf, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_eq, eq_comm]

/-- Whether an instruction's step needs only its operands written: a computation has a result on any. -/
def able : Instr Nat → Bool
  | .alu o _ xs => Nat.beq xs.length o.arity && o.supports (fun f => AluOp.bounded f)
  | .approx g _ _ xs => Nat.beq xs.length g.arity
  | _ => true

/-- The registers known after a line. -/
def after (known : Nat) (l : Line) : Nat := if l.1.isNone then known ||| bitsOf (Instr.dsts l.2) else known

/-- Line `p`'s operands and predicate are known, and what is known after it covers what is asked of each next line. -/
def settled (n : Nat) (known : Nat → Nat) (l : Line) (p : Nat) : Bool :=
  (operands l.2).all (Src.known (known p)) && l.1.all (fun g => (known p).testBit g.1) && able l.2 &&
    ((p + 1) :: targets n l.2).all fun q => Nat.ble n q || Nat.beq (known q &&& after (known p) l) (known q)

/-- **The registers written on every way to each line**, as checked bits; the first line knows the special registers. -/
structure Written {d : KDecoded} (T : Table d) where
  known : Nat → Nat
  ok : d.body.zipIdx.all (fun l => settled d.body.length known l.1 l.2) = true
  first : known 0 = 2 ^ d.sregs.length - 1

/-- `Written.known`'s values, proposed: one pass that joins at each line what its earlier predecessors know. -/
def readKnown (code : List Line) (first : Nat) : Array Nat :=
  (code.zipIdx.foldl (init := (#[], some first, ([] : List (Nat × Nat)))) fun (out, next, later) (l, p) =>
    let here := (later.filter (·.1 == p)).foldl (fun a q => some ((a.map (· &&& q.2)).getD q.2)) next
    let known := here.getD 0
    let then' := after known l
    let falls := !((l.2 matches .bra _ | .exit) && l.1.isNone)
    (out.push known, if falls && here.isSome then some then' else none,
      later.filter (·.1 != p) ++ if here.isSome then ((targets code.length l.2).filter (p < ·)).map (·, then') else [])).1

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {b e p q : Nat} {u : Fin ℓ.nthreads}

/-- The thread has not failed, and its registers known at its line have values. -/
def Written.Good (W : Written T) (s : State) : Prop :=
  s.fault = false ∧ (s.pc < d.body.length → ∀ x, (W.known s.pc).testBit x = true → (s.regs x).isSome)

/-- An executed line leaves its destinations written. -/
theorem written {env : Env Nat Loc} {i : Instr Nat} {s z : State} {r : StepOut Loc} (ok : lineOk i = true)
    (h : Took env s i r z) (clean : z.fault = false) {x : Nat} (hx : x ∈ Instr.dsts i) : (z.regs x).isSome := by
  have fold {A : Type} (f g : A → Nat) (xs : List A) (s : State) (h : (s.regs x).isSome ∨ x ∈ xs.map f) :
      ((xs.foldl (fun t a => t.set (f a) (g a)) s).regs x).isSome := by
    induction xs generalizing s with
    | nil => simpa using h
    | cons a xs ih =>
      apply ih
      by_cases eq : x = f a
      · left; simp [TState.set, eq]
      simpa [TState.set, eq] using h
  obtain ⟨ch, h⟩ := h
  cases i <;> simp only [lineOk, Bool.false_eq_true] at ok <;>
    simp only [Instr.dsts, List.mem_cons, List.not_mem_nil, or_false] at hx
  case alu =>
    simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, _, rfl⟩ := h; simp [hx, TState.set, TState.adv]
  case approx =>
    simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, _, _, _, rfl⟩ := h; simp [hx, TState.set, TState.adv]
  case unpack =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨n, _, _, rfl⟩ := h
    exact fold (fun y : Nat × Nat => y.1) _ _ s (.inr (by
      rw [show (fun y : Nat × Nat => y.1) = Prod.fst from rfl, List.zipIdx_map_fst]; exact hx))
  case ld =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨n, hn, fps, hf, _, hg, -, rfl⟩ := h
    have len := ((Option.guard_eq_some' _).mp hg).1
    exact fold (A := Nat × Val × Nat) (fun y => y.1) (fun y => y.2.2) _ s (.inr (by
      rw [show (fun y : Nat × Val × Nat => y.1) = Prod.fst from rfl, List.map_fst_zip (by omega)]; exact hx))
  case atom =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp [hx, TState.set, TState.adv]
  case bar b n f =>
    split at ok <;> simp_all
  case shfl =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    obtain ⟨-, s0, hs, regs⟩ := meetStep_unfaulted h clean
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hs
    rw [regs]
    rcases hx with rfl | rfl <;> simp only [TState.set, ite_true, Option.isSome_some]
    split <;> rfl
  case redux =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    obtain ⟨-, s0, hs, regs⟩ := meetStep_unfaulted h clean
    obtain rfl := Option.some.inj hs
    rw [regs]
    simp [hx, TState.set]

/-- An operand has a value where its register, among `K`, has one. -/
theorem has_value {K : Nat} {s : State} (has : ∀ x, K.testBit x = true → (s.regs x).isSome) {env : Env Nat Loc} {a : Src Nat}
    (known : Src.known K a = true) : ∃ n, s.val env a = some n := by
  cases a with
  | reg x => exact Option.isSome_iff_exists.mp (has x known)
  | disp x w k => obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (has x known); exact ⟨_, by simp only [TState.val, hn]; rfl⟩
  | imm n | shared n => exact ⟨_, rfl⟩

theorem all_some {A B : Type} {f : A → Option B} {xs : List A} (h : ∀ a ∈ xs, ∃ n, f a = some n) : ∃ ns, xs.mapM f = some ns :=
  Option.isSome_iff_exists.mp (Front.mapM_isSome fun a ha => Option.isSome_iff_exists.mpr (h a ha))

namespace Written
variable {W : Written T}

/-- What a line reads is known. -/
theorem reads (W : Written T) {l : Line} (h : T.line p = some l) : (∀ a ∈ operands l.2, Src.known (W.known p) a = true) ∧
    (∀ y ∈ l.1, (W.known p).testBit y.1 = true) ∧ able l.2 = true := by
  have := Table.checked W.ok h
  simp only [settled, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at this
  exact ⟨this.1.1.1, fun y hy => this.1.1.2 y hy, this.1.2⟩

/-- What is known at a next line was known before or is written by an unguarded line. -/
theorem next (W : Written T) {l : Line} (h : T.line p = some l) (hq : q ∈ (p + 1) :: targets d.body.length l.2) (lt : q < d.body.length)
    {x : Nat} (hx : (W.known q).testBit x = true) : (W.known p).testBit x = true ∨ l.1 = none ∧ x ∈ Instr.dsts l.2 := by
  have := Table.checked W.ok h
  simp only [settled, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at this
  rw [← (this.2 q hq).resolve_left (by omega), Nat.testBit_and, Bool.and_eq_true, after] at hx
  have hx := hx.2
  split at hx
  · rw [Nat.testBit_or, Bool.or_eq_true, testBit_bitsOf] at hx
    exact hx.imp_right fun w => ⟨Option.isNone_iff_eq_none.mp ‹_›, w⟩
  exact .inl hx

theorem Good.first (W : Written T) (t : Nat) : W.Good (ℓ.env d c t).start := by
  refine ⟨rfl, fun _ x hx => ?_⟩
  change (W.known 0).testBit x = true at hx
  rw [W.first, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hx
  change ((d.sregs[x]?).map _).isSome
  rw [List.getElem?_eq_getElem hx]
  rfl

/-- What is known after a line's step was known before it or is written by it. -/
theorem carries (W : Written T) {env : Env Nat Loc} (code : env.code = d.body) {s z : State} {r : StepOut Loc} {x : Nat}
    (had : (W.known s.pc).testBit x = true → (s.regs x).isSome) (v : Valid env s r z) (clean : z.fault = false) (inside : z.pc < d.body.length)
    (hx : (W.known z.pc).testBit x = true) : (z.regs x).isSome := by
  obtain ⟨-, g, i, site, F⟩ := stepFacts v
  have line : T.line s.pc = some (g, i) := by rw [← T.at_, ← code]; exact site
  have grew := W.next line (List.mem_cons.mpr (code ▸ Sweep.next_or (l := (g, i)) (F.pc clean))) inside hx
  rcases ran site v with ⟨-, st⟩ | ⟨hg, -, rfl⟩
  · by_cases w : x ∈ Instr.dsts i
    · exact written (Table.lineOk_of line) st clean w
    rw [F.regs clean x w]
    exact had (grew.resolve_right fun h => w h.2)
  exact had (grew.resolve_right fun h => by cases h.1; cases hg)

theorem Good.step {env : Env Nat Loc} (code : env.code = d.body) {s z : State} {r : StepOut Loc} (g : W.Good s)
    (v : Valid env s r z) (clean : z.fault = false) : W.Good z :=
  ⟨clean, fun inside x hx => W.carries code (g.2 (by
    obtain ⟨_, _, site⟩ := stands v
    rw [← code]; exact (List.getElem?_eq_some_iff.mp site).1) x) v clean inside hx⟩

/-- What a line reads has a value. -/
theorem Good.value {s : State} (g : W.Good s) {l : Line} (line : T.line s.pc = some l) {env : Env Nat Loc} {a : Src Nat}
    (ha : a ∈ operands l.2) : ∃ n, s.val env a = some n := has_value (g.2 (Table.inside line)) ((W.reads line).1 a ha)

theorem Good.values {s : State} (g : W.Good s) {l : Line} (line : T.line s.pc = some l) {env : Env Nat Loc} {xs : List (Src Nat)}
    (hx : ∀ a ∈ xs, a ∈ operands l.2) : ∃ ns, xs.mapM (s.val env) = some ns := all_some fun a ha => g.value line (hx a ha)

theorem Good.guard {s : State} (g : W.Good s) {l : Line} (line : T.line s.pc = some l) {env : Env Nat Loc} :
    ∃ a, l.1.eval env s = some a := by
  have known := (W.reads line).2.1
  obtain ⟨_ | ⟨x, pos⟩, i⟩ := l
  · exact ⟨true, rfl⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (g.2 (Table.inside line) x (known _ rfl))
  exact ⟨_, by simp only [Guard.eval, TState.val, hn]; rfl⟩

end Written

/-- A line without access or meeting. -/
def quiet : Instr Nat → Bool
  | .alu .. | .approx .. | .unpack .. | .bra _ | .exit => true
  | _ => false

/-- **What makes a line sound**, by what its instruction accesses: each thread executing it has a step, no access clashes with
those of the phase or of the tick, and a meeting finds everyone. -/
theorem can_line (F : Flat T ℓ) {W : Written T} {C : Cfg ℓ.nthreads} (good : ∀ u, W.Good (C.st u)) {g : Guard Nat} {i : Instr Nat}
    (line : T.line p = some (g, i))
    (able : ∀ u, (C.st u).pc = p → Act C u g → ∃ r z, Took (ℓ.env d c u) (C.st u) i r z ∧ Fits d c C u r ∧ z.fault = false)
    (warp : i.mask.isSome → g = none ∧ ∀ u v : Fin ℓ.nthreads, u.val / 32 = v.val / 32 → (C.st u).pc = p → (C.st v).pc = p)
    (bar : ends i = true → ∀ u, (C.st u).pc = p)
    (one : ∀ u, (C.st u).pc = p → Act C u g → ∀ fp k, touches (ℓ.env d c u) (read (C.st u)) i fp k →
      (∀ v fp' k', C.log v fp' k' → Compat v fp' k' u fp k) ∧
      (k = .read → ∀ l ∈ fp, ∀ v, v ≠ u → ¬May (Honest ℓ d) (ℓ.env d c v) true (C.head v) l) ∧
      ((∃ x m, k = .atom x m) → ∃ n, Holds C.mem fp n) ∧
      ∀ l ∈ fp, ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1 ≠ c → ¬May (Honest ℓ d) (ℓ.env d t.1 t.2) false (ℓ.env d t.1 t.2).start l)
    (two : ∀ u v, (C.st u).pc = p → (C.st v).pc = p → Act C u g → Act C v g → ∀ fp k fp' k',
      touches (ℓ.env d c u) (read (C.st u)) i fp k → touches (ℓ.env d c v) (read (C.st v)) i fp' k' → Compat u fp k v fp' k') : Can d c p C := by
  have acc {u} (on : (C.st u).pc = p) {r z} (v : Valid (ℓ.env d c u) (C.st u) r z) {fp k} (a : Acc r fp k) :=
    (acc_on F on line v fp k).mp a
  have this {u} (on : (C.st u).pc = p) {r z} (v : Valid (ℓ.env d c u) (C.st u) r z) {fp k} (a : Acc r fp k) :=
    one u on (acc on v a).1 fp k (acc on v a).2
  refine ⟨fun u on => ?_, fun u on r z v fp k a => (this on v a).1, fun u v on on' r z r' z' hv hv' fp k fp' k' h1 h2 =>
      two u v on on' (acc on hv h1).1 (acc on' hv' h2).1 fp k fp' k' (acc on hv h1).2 (acc on' hv' h2).2,
    fun u on r z v fp a => (this on v a).2.1 rfl, fun u on r z v fp x k a => (this on v a).2.2.1 ⟨x, k, rfl⟩,
    fun u on r z v fp k a => (this on v a).2.2.2, fun g' i' h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := (good u).guard (l := (g, i)) (by rw [on]; exact line) (env := ℓ.env d c u)
    cases a with
    | true =>
      obtain ⟨r, z, ⟨ch, st⟩, fits, clean⟩ := able u on ((act_iff ha).mp rfl)
      refine ⟨r, z, ?_, fits, clean⟩
      unfold Valid
      rw [Table.site line on]
      exact ⟨ch, by simp [Lachesis.step, (good u).1, ha, st]⟩
    | false => exact ⟨_, _, (Flow.skip (Table.site line on) ha (good u).1).1, ⟨by simp, by simp⟩, (good u).1⟩
  · cases h.symm.trans ((T.at_ p).trans line)
    exact warp
  · cases h.symm.trans ((T.at_ p).trans line)
    exact bar rfl

/-- A record without a load, whose meetings are the warp's offers, agrees with the machine. -/
theorem fits_of {C : Cfg ℓ.nthreads} {r : StepOut Loc} (h : ∀ st ∈ r.own, ∀ e ∈ st, (∀ fp sem v, e ≠ .acc ⟨fp, .read sem .ret v⟩) ∧
    ∀ l o ins, e = .meet l o ins → ins = offers ℓ d c C.st u) : Fits d c C u r :=
  ⟨fun st m _ _ _ e => absurd rfl ((h st m _ e).1 _ _ _), fun st m _ _ _ e => (h st m _ e).2 _ _ _ rfl⟩

/-- A computation has a result on any numbers. -/
theorem alu_took (W : Written T) {env : Env Nat Loc} {s : State} {g : Guard Nat} {o : AluOp} {x : Nat} {xs : List (Src Nat)}
    (line : T.line p = some (g, .alu o x xs)) {ns : List Nat} (hn : xs.mapM (s.val env) = some ns) :
    ∃ n, Took env s (.alu o x xs) ⟨[], []⟩ (s.set x n).adv := by
  have ok := (W.reads line).2.2
  simp only [able, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨n, gives⟩ := AluOp.exists_result o ok.2 ns
  exact ⟨n, n, by simp [Instr.step, hn, ok.1, gives]⟩

/-- **A computation, a branch or an exit always ticks.** -/
theorem can_quiet (F : Flat T ℓ) {W : Written T} {C : Cfg ℓ.nthreads} (good : ∀ u, W.Good (C.st u)) {g : Guard Nat}
    {i : Instr Nat} (line : T.line p = some (g, i)) (hq : quiet i = true) : Can d c p C := by
  have none' : ∀ {env s fp k}, ¬touches env s i fp k := by cases i <;> simp_all [quiet, touches]
  refine can_line F good line (fun u on act => ?_) (fun m => by cases i <;> simp_all [quiet, Instr.mask])
    (fun m => by cases i <;> simp_all [quiet, ends]) (fun _ _ _ _ _ tc => absurd tc none') fun _ _ _ _ _ _ _ _ _ _ tc => absurd tc none'
  have line' : T.line (C.st u).pc = some (g, i) := by rw [on]; exact line
  have clean := (good u).1
  cases i <;> simp only [quiet, Bool.false_eq_true] at hq
  case alu o x xs =>
    obtain ⟨ns, hn⟩ := (good u).values line' (env := ℓ.env d c u) (xs := xs) fun _ h => h
    obtain ⟨n, st⟩ := alu_took W line hn
    exact ⟨_, _, st, fits_of (by simp), clean⟩
  case approx op ftz x xs =>
    obtain ⟨ns, hn⟩ := (good u).values line' (env := ℓ.env d c u) (xs := xs) fun _ h => h
    obtain ⟨n, holds⟩ := Float.holds_total op ftz ns
    have ok := Nat.eq_of_beq_eq_true (W.reads line').2.2
    exact ⟨⟨[], []⟩, ((C.st u).set x n).adv, ⟨⟨(ns, n), holds⟩, by simp [Instr.step, hn, ok, Float.stepApprox]⟩, fits_of (by simp), clean⟩
  case unpack w xs a =>
    obtain ⟨n, hn⟩ := (good u).value line' (env := ℓ.env d c u) (a := a) (by simp [operands])
    refine ⟨⟨[], []⟩, _, ⟨(), by simp only [Instr.step, hn]; rfl⟩, fits_of (by simp), ?_⟩
    exact (foldl_set_fault (fun y : Nat × Nat => y.1) (fun y => bits n (y.2 * w) w) xs.zipIdx (C.st u)).trans clean
  case bra t => exact ⟨_, _, ⟨(), rfl⟩, fits_of (by simp), clean⟩
  case exit => exact ⟨_, _, ⟨(), rfl⟩, fits_of (by simp), clean⟩

/-! ## Registers whose value the launch fixes

The addresses a kernel writes come from the thread's place, constants and parameters through a few computations. Those
registers (`Fixed.set`) hold the same number in every state any path of steps reaches, whatever loads return (`Rough`), so
where a thread may write is known without running it. -/

/-- The launch makes instruction `i` give the number `v`, from the registers `f`: a computation's, or a parameter's. -/
def Gives (ℓ : KLaunch) (d : KDecoded) (f : Nat → Nat) : Instr Nat → Nat → Prop
  | .alu o _ xs, v => v = o.apply (xs.map (valueOf f))
  | .ld _ _ k _ (.imm a), v => ∀ ls, d.bytes k k a = some ls → Holds (ℓ.init d) ls v
  | _, _ => True

/-- Registers `f` hold what line `p` gives. -/
def Eqn (ℓ : KLaunch) (T : Table d) (f : Nat → Nat) (p : Nat) : Prop :=
  ∀ g i, T.line p = some (g, i) → ∀ x ∈ Instr.dsts i, Gives ℓ d f i (f x)

/-- Line `p` writes register `x`. -/
def Table.sets (T : Table d) (p x : Nat) : Bool := (T.line p).any fun l => (Instr.dsts l.2).any (Nat.beq x)

/-- Each line computes from registers none of the later ones, nor itself, writes. -/
def inOrder (T : Table d) : List Nat → Bool
  | [] => true
  | p :: ps => (T.line p).all (fun l =>
      (operands l.2).all (fun a => match a with
        | .reg y | .disp y .. => (p :: ps).all fun q => !T.sets q y
        | _ => true) &&
      (Instr.dsts l.2).all fun y => ps.all fun q => !T.sets q y) && inOrder T ps

/-- What a table of fixed registers must hold of line `p`: a fixed register is written by a listed line, unguarded, from fixed
registers or a parameter; nobody meets before line `before`, nor comes back there; and stores, and loads of the array, go to fixed addresses. -/
def steady (d : KDecoded) (set before : Nat) (order : List Nat) (l : Line) (p : Nat) : Bool :=
  ((Instr.dsts l.2).all (fun x => !set.testBit x) || order.any (Nat.beq p) && l.1.isNone &&
    match l.2 with
    | .alu o _ xs => detOp o && xs.all (Src.known set)
    | .ld .weak (.sp .param) k [_] (.imm a) => Nat.blt p before && Nat.blt 0 k && (d.bytes k k a).isSome
    | _ => false) &&
  (if Nat.blt p before then l.2.mask.isNone else (targets d.body.length l.2).all (Nat.ble before)) &&
  (match l.2 with
  | .st _ _ _ a _ | .atom _ _ _ _ _ a _ | .ld _ (.sp .shared) _ _ a => Src.known set a
  | _ => true)

/-- **The registers the launch fixes**, as bits, with the lines computing them in order. -/
structure Fixed {d : KDecoded} (T : Table d) where
  written : Written T
  set : Nat
  order : List Nat
  before : Nat
  ok : d.body.zipIdx.all (fun l => steady d set before order l.1 l.2) = true
  sorted : inOrder T order = true
  given : order.all (fun p => (T.line p).all fun l => (Instr.dsts l.2).all (Nat.ble d.sregs.length)) = true

/-- `Fixed`'s registers, lines and bound, proposed: one pass that takes every register written once, by a computation of
taken ones or a parameter's load. -/
def readFixed (code : List Line) (sregs : Nat) : Nat × List Nat × Nat :=
  let meets := (code.findIdx? fun l => l.2.mask.isSome).getD code.length
  let before := ((code.drop meets).flatMap fun l => targets code.length l.2).foldl min meets
  let writers := (code.flatMap fun l => Instr.dsts l.2).foldl (fun a x => a.modify x (· + 1)) (Array.replicate 100000 0)
  let out := code.zipIdx.foldl (init := (2 ^ sregs - 1, ([] : List Nat))) fun (taken, order) (l, p) =>
    let take := l.1.isNone && (Instr.dsts l.2).all (fun x => writers.getD x 0 == 1) && match l.2 with
      | .alu o _ xs => detOp o && xs.all (Src.known taken)
      | .ld .weak (.sp .param) _ [_] (.imm _) => p < before
      | _ => false
    if take then (taken ||| bitsOf (Instr.dsts l.2), p :: order) else (taken, order)
  (out.1, out.2.reverse, before)

/-- A number held by given bytes, each a byte. -/
theorem Holds.exists {mem : Loc → Val} {fp : List Loc} (h : ∀ l ∈ fp, ∃ n < 2 ^ 8, mem l = .num n) : ∃ n, Holds mem fp n := by
  induction fp with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons l fp ih =>
    obtain ⟨n, lt, at_⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨a, la, ha⟩ := h l (List.mem_cons_self ..)
    refine ⟨a + 2 ^ 8 * n, ?_, fun j l' hj => ?_⟩
    · rw [List.length_cons, Nat.mul_succ, Nat.pow_add]; omega
    cases j with
    | zero => cases hj; rw [ha]; simp only [bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; congr 1; omega
    | succ j =>
      rw [at_ j l' hj]
      simp only [bits, Nat.mul_succ, Nat.add_comm (8 * j) 8, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 3
      omega

/-- Parameters hold numbers from the start. -/
theorem init_param {l : Loc} (h : d.V.spaceOf l = .param) : ∃ n < 2 ^ 8, ℓ.init d l = .num n := by
  cases l with
  | byte v p b =>
    cases p with
    | some p => obtain ⟨_, _ | _⟩ := p <;> cases h
    | none =>
      simp only [Vars.spaceOf] at h
      split at h <;> cases h
      rename_i var
      simp only [KLaunch.init, Loc.init]
      split
      · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
      split
      · exact ⟨_, Fin.isLt _, rfl⟩
      rename_i none'
      obtain ⟨x, hx, hv⟩ := List.any_eq_true.mp var
      exact absurd (List.find?_eq_none.mp none' x hx) (by simp_all)
  | _ => cases h

/-- The bytes a parameter's address names are the parameter's. -/
theorem bytes_param {al k n : Nat} {ls : List Loc} (h : d.bytes al k n = some ls) : ∀ l ∈ ls, d.V.spaceOf l = .param := by
  simp only [KDecoded.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, h⟩ := h
  intro l hl
  obtain ⟨j, -, h⟩ := mem_mapM h hl
  simp only [Vars.locateIn, Vars.locate] at h
  obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h
  cases h
  have hv := List.mem_filter.mp hv
  have sp : v.space = .param := by simpa using hv.2
  rw [sp]
  simp only [Vars.spaceOf]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨v, hv.1, by simp [sp]⟩)]

private theorem solved (ℓ : KLaunch) {ps : List Nat} (h : inOrder T ps = true) (start : Nat → Nat) :
    ∃ f, (∀ p ∈ ps, Eqn ℓ T f p) ∧ ∀ x, (∀ p ∈ ps, T.sets p x = false) → f x = start x := by
  induction ps generalizing start with
  | nil => exact ⟨start, by simp, fun _ _ => rfl⟩
  | cons p ps ih =>
    simp only [inOrder, Bool.and_eq_true] at h
    have some_ (i : Instr Nat) : ∃ v, Gives ℓ d start i v := by
      cases i with
      | alu o _ xs => exact ⟨_, rfl⟩
      | ld _ _ k _ a => cases a with
        | imm a =>
          cases hb : d.bytes k k a with
          | none => exact ⟨0, fun ls h => by cases hb.symm.trans h⟩
          | some ls =>
            obtain ⟨n, hn⟩ := Holds.exists fun l hl => init_param (ℓ := ℓ) (bytes_param hb l hl)
            exact ⟨n, fun ls h => by cases hb.symm.trans h; exact hn⟩
        | _ => exact ⟨0, trivial⟩
      | _ => exact ⟨0, trivial⟩
    obtain ⟨v, hv⟩ := some_ ((T.line p).elim .exit (·.2))
    obtain ⟨f, eqns, same⟩ := ih h.2 fun x => if T.sets p x then v else start x
    have old : ∀ y, (∀ r ∈ p :: ps, T.sets r y = false) → f y = start y := fun y hy => by
      rw [same y fun r hr => hy r (List.mem_cons_of_mem _ hr), hy p (List.mem_cons_self ..)]; rfl
    refine ⟨f, List.forall_mem_cons.mpr ⟨fun g i line x hx => ?_, eqns⟩, old⟩
    simp only [line, Option.all_some, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rw [same x (h.1.2 x hx), ite_eq_left (by simpa [Table.sets, line] using hx)]
    rw [line, Option.elim_some] at hv
    cases i with
    | alu o _ xs =>
      simp only [Gives] at hv ⊢
      rw [hv]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      have := h.1.1 a ha
      cases a <;> simp only [valueOf]
      all_goals
        simp only [List.all_eq_true, Bool.not_eq_true'] at this
        rw [old _ this]
    | ld _ _ k _ a => cases a <;> simpa only [Gives] using hv
    | _ => simp only [Gives]

namespace Fixed
variable {K : Fixed T} {f : Nat → Nat} {t : Nat}

/-- **A line that writes a fixed register** is an unguarded one of the list: a computation on fixed registers, or a parameter's load. -/
theorem makes (K : Fixed T) {g : Guard Nat} {i : Instr Nat} (h : T.line p = some (g, i)) {x : Nat} (w : x ∈ Instr.dsts i)
    (fixed : K.set.testBit x = true) : p ∈ K.order ∧ g = none ∧
      ((∃ o xs, i = .alu o x xs ∧ detOp o = true ∧ ∀ a ∈ xs, Src.known K.set a = true) ∨
        ∃ k a ls, i = .ld .weak (.sp .param) k [x] (.imm a) ∧ p < K.before ∧ 0 < k ∧ d.bytes k k a = some ls) := by
  have ok := Table.checked K.ok h
  simp only [steady, Bool.and_eq_true] at ok
  have ok := (Bool.or_eq_true_iff.mp ok.1.1).resolve_left fun no => by simpa [fixed] using List.all_eq_true.mp no x w
  simp only [Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨q, hq, rfl⟩, un⟩, form⟩ := ok
  refine ⟨hq, Option.isNone_iff_eq_none.mp un, ?_⟩
  split at form <;> simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.false_eq_true] at form <;>
    obtain rfl : x = _ := by simpa [Instr.dsts] using w
  · exact .inl ⟨_, _, rfl, form⟩
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp form.2
  exact .inr ⟨_, _, ls, rfl, form.1.1, form.1.2, hls⟩

/-- Before line `before` nobody meets, and no later line leads there. -/
theorem early (K : Fixed T) {l : Line} (h : T.line p = some l) : (p < K.before → l.2.mask = none) ∧
    ∀ q ∈ (p + 1) :: targets d.body.length l.2, q < K.before → p < K.before := by
  have ok := Table.checked K.ok h
  simp only [steady, Bool.and_eq_true] at ok
  have ok := ok.1.2
  split at ok <;> rename_i lt <;> simp only [Nat.blt_eq] at lt
  · exact ⟨fun _ => Option.isNone_iff_eq_none.mp ok, fun _ _ _ => lt⟩
  refine ⟨fun h => absurd h lt, fun q hq h => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · omega
  have := List.all_eq_true.mp ok q hq
  simp only [Nat.ble_eq] at this
  omega

/-- `f` gives each fixed register of thread `t` its number. -/
def Of (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) (f : Nat → Nat) : Prop :=
  (∀ p ∈ K.order, Eqn ℓ T f p) ∧ ∀ x < d.sregs.length, f x = ((ℓ.env d c t).start.regs x).getD 0

theorem exists_of (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) : ∃ f, K.Of c t f := by
  obtain ⟨f, eqns, same⟩ := solved ℓ (T := T) K.sorted fun x => ((ℓ.env d c t).start.regs x).getD 0
  refine ⟨f, eqns, fun x hx => same x fun p hp => ?_⟩
  have := List.all_eq_true.mp K.given p hp
  cases line : T.line p <;> simp_all [Table.sets]
  intro y hy; have := this y hy; omega

/-- **What every path of issued steps keeps**: the fixed registers have their numbers wherever they have one, and have one
where every way has written it; and nobody has met before line `before`. -/
structure Rough (K : Fixed T) (f : Nat → Nat) (s : State) : Prop where
  held : ∀ x, K.set.testBit x = true → ∀ v, s.regs x = some v → v = f x
  full : s.pc < d.body.length → ∀ x, K.set.testBit x = true → (K.written.known s.pc).testBit x = true → (s.regs x).isSome
  meets : s.pc < K.before → s.meets = 0 ∧ s.fault = false
  /-- a failure leaves its thread at a collective -/
  struck : s.fault = true → ∃ g i, d.body[s.pc]? = some (g, i) ∧ i.mask.isSome

theorem Rough.first (h : K.Of c t f) : K.Rough f (ℓ.env d c t).start := by
  refine ⟨fun x _ v hv => ?_, fun lt x _ hx => (Written.Good.first (c := c) K.written t).2 lt x hx, fun _ => ⟨rfl, rfl⟩, nofun⟩
  have : x < d.sregs.length := by
    by_contra no
    change (d.sregs[x]?).map _ = _ at hv
    rw [List.getElem?_eq_none (by omega)] at hv
    cases hv
  rw [h.2 x this, hv]; rfl

theorem Rough.value (F : Flat T ℓ) {s : State} (h : K.Rough f s) {a : Src Nat} (known : Src.known K.set a = true) {n : Nat}
    (hn : s.val (ℓ.env d c t) a = some n) : n = valueOf f a := by
  cases a with
  | reg x => exact h.held x known n hn
  | disp x w k =>
    simp only [TState.val, Option.map_eq_some_iff] at hn
    cases hv : s.regs x with
    | none => simp [hv] at hn
    | some v => simp [hv] at hn; rw [← hn, valueOf, h.held x known v hv]
  | imm m => exact (Option.some.inj hn).symm
  | shared m => simpa [TState.val, F.window, valueOf, eq_comm] using hn

theorem Rough.values (F : Flat T ℓ) {s : State} (h : K.Rough f s) {xs : List (Src Nat)}
    (known : ∀ a ∈ xs, Src.known K.set a = true) {ns : List Nat} (hn : xs.mapM (s.val (ℓ.env d c t)) = some ns) :
    xs.map (valueOf f) = ns := vals_of (fun a ha _ hn => (h.value F (known a ha) hn).symm) hn

/-- A parameter's load reads its bytes. -/
private theorem param {k a : Nat} {ls : List Loc} (h : d.bytes k k a = some ls) :
    (ℓ.env d c t).elems (.sp .param) k 1 a = some [ls] ∧ ls.length = k := by
  refine ⟨by rw [Env.elems_one, (KLaunch.kenv ℓ d c t).bytes _ _ _ _ h]; rfl, ?_⟩
  simp only [KDecoded.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, h⟩ := h
  simpa using (mapM_getElem? h).1

theorem Rough.step (F : Flat T ℓ) (of : K.Of c t f) {s z : State} {r : StepOut Loc} (h : K.Rough f s)
    (tells : Honest ℓ d s r) (v : Valid (ℓ.env d c t) s r z) (clean : z.fault = false) : K.Rough f z := by
  obtain ⟨-, g, i, site, facts⟩ := stepFacts v
  have line : T.line s.pc = some (g, i) := (T.at_ _).symm.trans site
  refine ⟨fun x hx n hn => ?_, fun lt x hx => K.written.carries rfl (h.full (Table.inside line) x hx) v clean lt, fun lt => ?_,
    fun hf => by rw [clean] at hf; cases hf⟩
  swap
  · have lt := (K.early line).2 _ (List.mem_cons.mpr (Sweep.next_or (l := (g, i)) (facts.pc clean))) lt
    exact ⟨by rw [facts.meets clean, (h.meets lt).1, (K.early line).1 lt]; simp, clean⟩
  by_cases w : x ∈ Instr.dsts i
  swap
  · rw [facts.regs clean x w] at hn; exact h.held x hx n hn
  rcases ran site v with ⟨-, ch, ran⟩ | ⟨-, -, rfl⟩
  swap
  · exact h.held x hx n hn
  obtain ⟨hq, -, form⟩ := K.makes line w hx
  have eqn := of.1 _ hq _ _ line x w
  rcases form with ⟨o, xs, rfl, det, known⟩ | ⟨k, a, ls, rfl, lt, pos, hls⟩ <;> simp only [Gives] at eqn
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨ns, hns, _, ⟨-, gives⟩, -, rfl⟩ := ran
    simp [TState.adv, TState.set] at hn
    subst hn
    rw [eqn, h.values F known hns]
    simpa [AluOp.gives, detOp_unspec det] using gives
  obtain ⟨at_, size⟩ := param (ℓ := ℓ) (c := c) (t := t) hls
  simp only [Instr.step, loadStep, TState.val, List.length_singleton, at_, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ran
  obtain ⟨_, ⟨len, all⟩, rfl, rfl⟩ := ran
  obtain ⟨⟨w', m⟩, rfl⟩ := List.length_eq_one_iff.mp len
  simp [TState.adv, TState.set] at hn
  subst hn
  have holds := eqn ls hls
  have := tells (h.meets lt).1 [.acc ⟨ls, .read .weak .ret w'⟩] (by simp) ls .weak w' (by simp)
    (by rintro rfl; simp at size; omega) (bytes_param hls) _ holds
  have load := all (w', m) (by simp)
  rw [this, Loaded] at load
  exact load.trans (by rw [← size]; exact Nat.mod_eq_of_lt holds.1)

/-- A line that writes a fixed register has a step: its sources are written. -/
theorem Rough.runs {s : State} (h : K.Rough f s) {g : Guard Nat} {i : Instr Nat}
    (site : (ℓ.env d c t).code[s.pc]? = some (g, i)) {x : Nat} (w : x ∈ Instr.dsts i) (fixed : K.set.testBit x = true) :
    ∃ r z, Valid (ℓ.env d c t) s r z := by
  have line : T.line s.pc = some (g, i) := (T.at_ _).symm.trans site
  obtain ⟨-, rfl, form⟩ := K.makes line w fixed
  have clean (m : i.mask = none) : s.fault = false := by
    by_contra hf
    obtain ⟨_, _, site', m'⟩ := h.struck (by simpa using hf)
    cases Option.some.inj (site'.symm.trans site)
    simp [m] at m'
  rcases form with ⟨o, xs, rfl, -, known⟩ | ⟨k, a, ls, rfl, -, -, hls⟩
  · obtain ⟨ns, hn⟩ : ∃ ns, xs.mapM (s.val (ℓ.env d c t)) = some ns := all_some fun a ha => by
      refine has_value (K := K.set &&& K.written.known s.pc) (fun x hx => ?_) ?_
      · rw [Nat.testBit_and, Bool.and_eq_true] at hx; exact h.full (Table.inside line) x hx.1 hx.2
      have h1 := known a ha
      have h2 := (K.written.reads line).1 a ha
      cases a <;> simp_all [Src.known]
    obtain ⟨n, ch, st⟩ := alu_took K.written line hn
    exact ⟨_, _, valid_of site (clean rfl) st⟩
  obtain ⟨n, holds⟩ := Holds.exists (mem := ℓ.init d) fun l hl => init_param (ℓ := ℓ) (bytes_param hls l hl)
  obtain ⟨at_, size⟩ := param (ℓ := ℓ) (c := c) (t := t) hls
  have lt : n % 2 ^ (8 * k) = n := Nat.mod_eq_of_lt (by rw [← size]; exact holds.1)
  exact ⟨⟨[[.acc ⟨ls, .read .weak .ret (.num n)⟩]], []⟩, (s.set x n).adv,
    valid_of (c := [(.num n, n)]) site (clean rfl) (by simp [Instr.step, loadStep, at_, TState.val, Loaded, lt])⟩

/-- Where an issued step leaves its thread: at the line where it failed, at the next one past a line without a step, or where the
line goes. -/
theorem _root_.Lachesis.Lockstep.Issue.goes {env : Env Nat Loc} {s z : State} {r : StepOut Loc} (v : Issue env s r z) {g : Guard Nat}
    {i : Instr Nat} (site : env.code[s.pc]? = some (g, i)) :
    z.pc = s.pc ∨ z.pc = s.pc + 1 ∧ Prog.NoStep env s ∨ ∃ a : State, a.pc = s.pc ∧ nextPc env a g i = some z.pc := by
  have stepped {a b : State} {r' : StepOut Loc} (pc : a.pc = s.pc) (v : Valid env a r' b) :
      b.pc = s.pc ∨ ∃ a : State, a.pc = s.pc ∧ nextPc env a g i = some b.pc := by
    cases hb : b.fault with
    | true => exact .inl (by rw [Warp.fault_state v hb]; exact pc)
    | false =>
      obtain ⟨-, g', i', site', facts⟩ := stepFacts v
      rw [pc, site] at site'
      cases site'
      exact .inr ⟨a, pc, facts.pc hb⟩
  rcases v with v | ⟨no, -, -, e | ⟨a, r', b, pc, v, e⟩, -⟩
  · exact (stepped rfl v).imp_right .inr
  · exact .inr (.inl ⟨e, no⟩)
  · rw [e]; exact (stepped pc v).imp_right .inr

/-- A failure too: a failed collective leaves the registers, and the passing of a line those of other lines. -/
theorem Rough.issue (F : Flat T ℓ) (of : K.Of c t f) {s z : State} {r : StepOut Loc} (h : K.Rough f s)
    (tells : Honest ℓ d s r) (v : Issue (ℓ.env d c t) s r z) : K.Rough f z := by
  rcases id v with v' | ⟨no, -, eq, -, _, _, site', -, regs⟩
  · cases hf : z.fault with
    | false => exact h.step F of tells v' hf
    | true =>
      obtain ⟨g, i, _, _, site, meets, -⟩ := Warp.step_fault v' hf
      rw [Warp.fault_state v' hf]
      refine ⟨h.held, h.full, fun lt => ?_, fun _ => ⟨g, i, site, meets⟩⟩
      rw [(K.early ((T.at_ _).symm.trans site)).1 lt] at meets
      cases meets
  obtain ⟨⟨g, i⟩, site⟩ := Option.ne_none_iff_exists'.mp no.1
  have line : T.line s.pc = some (g, i) := (T.at_ _).symm.trans site
  -- no line without a step writes a fixed register
  have off : ∀ x ∈ Instr.dsts i, K.set.testBit x = true → False := fun x w fixed => by
    obtain ⟨r, z, v⟩ := h.runs site w fixed
    exact no.2 r z v
  have same : ∀ x, K.set.testBit x = true → z.regs x = s.regs x := fun x fixed => by
    cases site.symm.trans site'
    have := regs x
    rwa [ite_eq_right fun w => off x w fixed] at this
  have goes : z.pc = s.pc ∨ z.pc ∈ (s.pc + 1) :: targets d.body.length i := by
    rcases v.goes site with e | ⟨e, -⟩ | ⟨a, pc, next⟩
    · exact .inl e
    · exact .inr (List.mem_cons.mpr (.inl e))
    · exact .inr (List.mem_cons.mpr (pc ▸ Sweep.next_or (l := (g, i)) next))
  refine ⟨fun x hx v hv => h.held x hx v (same x hx ▸ hv), fun lt x hx known => ?_, fun lt => ?_, fun hf => by rw [eq] at hf; cases hf⟩
  · rw [same x hx]
    refine h.full (Table.inside line) x hx ?_
    rcases goes with e | m
    · exact e ▸ known
    exact (K.written.next line m lt known).resolve_right fun ⟨_, w⟩ => off x w hx
  obtain ⟨m, f'⟩ := h.meets (goes.elim (fun e => e ▸ lt) fun m => (K.early line).2 _ m lt)
  rw [eq]
  exact ⟨by change s.meets + s.fault.toNat = 0; rw [m, f']; rfl, rfl⟩

/-- The numbers of thread `(c, t)`'s fixed registers. -/
noncomputable def val (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) : Nat → Nat := (K.exists_of c t).choose

theorem val_of (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) : K.Of c t (K.val c t) := (K.exists_of c t).choose_spec

/-- A fixed register's number, by its computation. -/
theorem val_alu (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) {g : Guard Nat} {o : AluOp} {x : Nat} {xs : List (Src Nat)}
    (h : K.order.any (Nat.beq p) = true) (line : T.line p = some (g, .alu o x xs)) :
    K.val c t x = o.apply (xs.map (valueOf (K.val c t))) := by
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp h
  obtain rfl := Nat.beq_eq.mp eq
  exact (K.val_of c t).1 _ hq _ _ line x (List.mem_singleton_self _)

/-- One loaded from a parameter. -/
theorem val_param (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) {g : Guard Nat} {s : Strength Rd} {w : Win} {k x a : Nat}
    (h : K.order.any (Nat.beq p) = true) (line : T.line p = some (g, .ld s w k [x] (.imm a))) {ls : List Loc}
    (at_ : d.bytes k k a = some ls) : Holds (ℓ.init d) ls (K.val c t x) := by
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp h
  obtain rfl := Nat.beq_eq.mp eq
  exact (K.val_of c t).1 _ hq _ _ line x (List.mem_singleton_self _) ls at_

/-- A special register's. -/
theorem val_start (K : Fixed T) (c : Fin ℓ.nctas) (t : Nat) {x : Nat} (h : x < d.sregs.length) :
    K.val c t x = ((ℓ.env d c t).start.regs x).getD 0 := (K.val_of c t).2 x h

end Fixed

/-! ## Where a thread may write -/

/-- The lines that write memory reachable from each line, past no barrier; checked line by line. -/
structure Reach {d : KDecoded} (T : Table d) where
  near : Nat → List Nat
  ok : d.body.zipIdx.all (fun l => (!stores l.1.2 || (near l.2).any (Nat.beq l.2)) &&
    if ends l.1.2 then l.1.1.isNone else (succs l.2 l.1.1 l.1.2).all fun q =>
      Nat.ble d.body.length q || (near q).all fun m => (near l.2).any (Nat.beq m)) = true

/-- `Reach.near`'s values, proposed: backwards passes, as many as loops are nested and one more. -/
def readNear (code : List Line) (passes : Nat := 3) : Array (List Nat) :=
  let lines := code.zipIdx.reverse
  (List.range passes).foldl (init := Array.replicate code.length []) fun out _ =>
    lines.foldl (init := out) fun out (l, p) =>
      let next := if ends l.2 then [] else (succs p l.1 l.2).flatMap fun q => out.getD q []
      out.set! p ((if stores l.2 then [p] else []) ++ next).dedup

theorem Reach.at_ (R : Reach T) {g : Guard Nat} {i : Instr Nat} (h : T.line p = some (g, i)) :
    (stores i = true → p ∈ R.near p) ∧ (ends i = true → g = none) ∧
      (ends i = false → ∀ q ∈ succs p g i, q < d.body.length → ∀ m ∈ R.near q, m ∈ R.near p) := by
  have := List.all_eq_true.mp R.ok ((g, i), p) (List.mk_mem_zipIdx_iff_getElem?.2 ((T.at_ p).trans h))
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨fun st => ?_, fun en => ?_, fun en q hq lt m hm => ?_⟩
  · have := h1.resolve_left (by simp [st])
    simpa [Nat.beq_eq] using this
  · rw [ite_eq_left en] at h2; exact Option.isNone_iff_eq_none.mp h2
  rw [ite_eq_right (by simp [en])] at h2
  have := List.all_eq_true.mp h2 q hq
  simp only [Bool.or_eq_true, Nat.ble_eq] at this
  have := List.all_eq_true.mp (this.resolve_left (by omega)) m hm
  simpa [Nat.beq_eq] using this

/-- An executed line's address in shared memory, or where it writes, is the one the fixed registers give. -/
theorem Fixed.Rough.address {K : Fixed T} (F : Flat T ℓ) {t : Nat} {f : Nat → Nat} {s z : State} {r : StepOut Loc} (rough : K.Rough f s)
    {g : Guard Nat} {i : Instr Nat} (line : T.line p = some (g, i)) (st : Took (ℓ.env d c t) s i r z) {wr : Bool} {w : Win} {k m : Nat}
    {a : Src Nat} (ac : access i = some (wr, w, k, m, a)) (h : wr = true ∨ w = .sp .shared) : read s a = valueOf f a := by
  have ok := Table.checked K.ok line
  simp only [steady, Bool.and_eq_true] at ok
  obtain ⟨ch, st⟩ := st
  obtain ⟨n, hn⟩ : ∃ n, s.val (ℓ.env d c t) a = some n := by
    cases i <;> cases ac <;> simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at st <;>
      exact ⟨_, st.choose_spec.1⟩
  rw [F.val hn]
  refine rough.value F ?_ hn
  cases i <;> cases ac
  case ld => obtain rfl := h.resolve_left (by decide); exact ok.2
  all_goals exact ok.2

/-- What a step writes, its line writes at the address the fixed registers give. -/
theorem wrote_fixed {K : Fixed T} (F : Flat T ℓ) {t : Nat} {f : Nat → Nat} {s z : State} {r : StepOut Loc} (rough : K.Rough f s)
    (v : Valid (ℓ.env d c t) s r z) {fp : List Loc} {k : Kind} (acc : Acc r fp k) (w : k ≠ .read) {l : Loc} (m : l ∈ fp) :
    ∃ g i, T.line s.pc = some (g, i) ∧ s.pc ∈ T.writers ∧ stores i = true ∧ wrote (ℓ.env d c t) (valueOf f) i l := by
  obtain ⟨g, i, site⟩ := stands v
  have line : T.line s.pc = some (g, i) := (T.at_ _).symm.trans site
  have st := ((ran site v).resolve_right fun ⟨_, e, _⟩ => acc_empty (e ▸ acc)).2
  obtain ⟨_, _, _, _, a, _, ac, hf, hm, wr⟩ := touches_access ((acc_iff F (Table.lineOk_of line) st fp k).mp acc)
  cases wr w
  have by_ : wrote (ℓ.env d c t) (valueOf f) i l := ⟨_, _, _, _, _, ac, rough.address F line st ac (.inl rfl) ▸ hf, fp, hm, m⟩
  have st := wrote_stores by_
  exact ⟨g, i, line, Table.writers_mem line st, st, by_⟩

/-- **Where a path of steps writes**: at a line that writes memory, before the next barrier if the path passes none, at the
address the thread's fixed registers give. -/
theorem May.where {K : Fixed T} (R : Reach T) (F : Flat T ℓ) {t : Nat} {f : Nat → Nat} (of : K.Of c t f) {free : Bool} {s : State}
    {l : Loc} (h : May (Honest ℓ d) (ℓ.env d c t) free s l) (rough : K.Rough f s) :
    ∃ m g i, T.line m = some (g, i) ∧ m ∈ T.writers ∧ (free = true → m ∈ R.near s.pc) ∧
      wrote (ℓ.env d c t) (valueOf f) i l := by
  induction h with
  | @here s z r l fp k _ v acc w m =>
    obtain ⟨g, i, line, wr, st, by_⟩ := wrote_fixed F rough v acc w m
    exact ⟨s.pc, g, i, line, wr, fun _ => (R.at_ line).1 st, by_⟩
  | @later s z r l tells v bar more ih =>
    obtain ⟨m, g, i, line, wr, near, w⟩ := ih (rough.issue F of tells v)
    refine ⟨m, g, i, line, wr, fun hf => ?_, w⟩
    have at_ {s' z' r'} (v : Issue (ℓ.env d c t) s' r' z') : ∃ g i, (ℓ.env d c t).code[s'.pc]? = some (g, i) :=
      v.elim stands fun ⟨no, _⟩ => let ⟨⟨g, i⟩, h⟩ := Option.ne_none_iff_exists'.mp no.1; ⟨g, i, h⟩
    have inside : z.pc < d.body.length := by
      obtain ⟨_, _, site⟩ : ∃ g i, (ℓ.env d c t).code[z.pc]? = some (g, i) := by
        cases more with
        | here _ v => exact stands v
        | later _ v => exact at_ v
      exact (List.getElem?_eq_some_iff.mp site).1
    obtain ⟨g', i', site⟩ := at_ v
    have line' : T.line s.pc = some (g', i') := (T.at_ _).symm.trans site
    obtain ⟨-, unguarded, pass⟩ := R.at_ line'
    -- the line left, no barrier, leads to the next one
    have on (next : z.pc ∈ succs s.pc g' i') : m ∈ R.near s.pc := by
      refine pass ?_ _ next inside m (near hf)
      by_contra hb
      cases unguarded (by simpa using hb)
      cases i' <;> simp only [ends, not_true_eq_false, not_false_eq_true] at hb
      exact absurd site (bar hf _ _ _)
    rcases v.goes site with e | ⟨e, no⟩ | ⟨a, pc, next⟩
    · exact e ▸ near hf
    swap
    · exact on (pc ▸ (nextPc_mem next).resolve_right (Nat.ne_of_lt inside))
    refine on ?_
    rw [e]
    cases g' with
    | some _ => cases i' <;> simp [succs]
    | none =>
      -- an unguarded branch or exit has a step, and no collective is one
      have runs {u q} (hs : ∀ hf : s.fault = false, Valid (ℓ.env d c t) s u q) (hm : i'.mask = none) : False := by
        cases hf : s.fault with
        | false => exact no.2 _ _ (hs hf)
        | true =>
          obtain ⟨_, _, site', m⟩ := rough.struck hf
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (site'.symm.trans site))
          simp [hm] at m
      have ok := Table.lineOk_of line'
      cases i' <;> simp only [lineOk, Bool.false_eq_true] at ok <;> first
        | exact (runs (fun hf => valid_of (c := ()) site hf rfl) rfl).elim
        | simp [succs]

/-! ## The invariant every tick keeps -/

/-- **What holds in a fixed register is its number.** -/
theorem Fixed.Rough.read {K : Fixed T} {f : Nat → Nat} {s : State} (h : K.Rough f s) {x : Nat} (fixed : K.set.testBit x = true)
    (has : (s.regs x).isSome) : (s.regs x).getD 0 = f x := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp has
  rw [hv, h.held x fixed v hv]; rfl

/-- No thread of any CTA has a line that writes byte `l`. -/
def Untouched (K : Fixed T) (l : Loc) : Prop := ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∀ m ∈ T.writers, ∀ g i,
  T.line m = some (g, i) → ¬wrote (ℓ.env d t.1 t.2) (valueOf (K.val t.1 t.2)) i l

theorem untouched_param {K : Fixed T} {l : Loc} (h : d.V.spaceOf l = .param) : Untouched (ℓ := ℓ) K l := by
  rintro _ _ _ _ _ line ⟨_, _, _, _, _, ac, hf, fp, m1, m2⟩
  obtain ⟨ok, no⟩ := access_ok (Table.lineOk_of line) ac
  exact (near_elems ok hf fp m1).2.2 T.plain.names (no rfl) l m2 h

/-- **What holds of the CTA at every line**, from its launch on: nobody has failed and every register to be read is written,
the fixed registers have their numbers, now and at the phase's start, and bytes no line writes are as launched. -/
structure Sound (W : Written T) (K : Fixed T) (C : Cfg ℓ.nthreads) : Prop where
  good : ∀ u, W.Good (C.st u)
  rough : ∀ u : Fin ℓ.nthreads, K.Rough (K.val c u) (C.st u)
  head : ∀ u : Fin ℓ.nthreads, K.Rough (K.val c u) (C.head u)
  kept : ∀ l, Untouched (ℓ := ℓ) K l → C.mem l = ℓ.init d l ∧ ∀ u fp k, C.log u fp k → l ∈ fp → k = .read

variable {W : Written T} {K : Fixed T}

theorem Sound.first : Sound (c := c) W K (Lockstep.first d c) :=
  ⟨fun u => Written.Good.first W u, fun u => .first (K.val_of c u), fun u => .first (K.val_of c u),
    fun _ _ => ⟨rfl, fun _ _ _ h => h.elim⟩⟩

theorem Sound.tick (F : Flat T ℓ) {C C' : Cfg ℓ.nthreads} {r : Fin ℓ.nthreads → StepOut Loc} (h : Sound (c := c) W K C)
    (tick : Tick d c p C C' r) : Sound (c := c) W K C' := by
  have st : ∀ u, W.Good (C'.st u) ∧ K.Rough (K.val c u) (C'.st u) := by
    intro u
    by_cases on : (C.st u).pc = p
    · obtain ⟨v, fits, clean⟩ := tick.moved u on
      refine ⟨(h.good u).step rfl v clean, (h.rough u).step F (K.val_of c u) ?_ v clean⟩
      intro _ st m fp sem w acc _ par n hn
      obtain ⟨n', rfl, hn'⟩ := fits.loads st m fp sem w acc
      have : Holds (ℓ.init d) fp n' :=
        ⟨hn'.1, fun j l at_ => ((h.kept l (untouched_param (par l (List.mem_of_getElem? at_)))).1).symm.trans (hn'.2 j l at_)⟩
      rw [this.unique hn]
    rw [tick.still u on]; exact ⟨h.good u, h.rough u⟩
  refine ⟨fun u => (st u).1, fun u => (st u).2, fun u => ?_, fun l un => ?_⟩
  · rw [tick.head]; split
    · exact (st u).2
    exact h.head u
  obtain ⟨same, reads⟩ := h.kept l un
  refine ⟨?_, fun u fp k hl m => ?_⟩
  · have := tick.mem
    split at this
    · exact (this.kept l reads).trans same
    rw [this]; exact same
  obtain ⟨-, hl | ⟨on, acc⟩⟩ := (tick.log u fp k).mp hl
  · exact reads u fp k hl m
  by_contra w
  obtain ⟨v, -, -⟩ := tick.moved u on
  obtain ⟨g, i, line, wr, -, by_⟩ := wrote_fixed F (h.rough u) v acc w m
  exact un (c, u) _ wr g i line by_

/-- A fixed register written on every way to where a thread stands holds its number. -/
theorem Sound.value {C : Cfg ℓ.nthreads} (h : Sound (c := c) W K C) {u : Fin ℓ.nthreads} (on : (C.st u).pc = p)
    (inside : p < d.body.length) {x : Nat} (fixed : K.set.testBit x = true) (known : (W.known p).testBit x = true) :
    V C u x = K.val c u x :=
  (h.rough u).read fixed ((h.good u).2 (by omega) x (by rw [on]; exact known))

/-- The invariant holds along a sweep. -/
theorem Sweep.sound {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} (S : Sweep T c b e C r)
    (h : Sound (c := c) W K (C b)) (lo : b ≤ p) (hi : p ≤ e) : Sound (c := c) W K (C p) :=
  S.along (P := fun p => Sound (c := c) W K (C p)) le_rfl lo hi h (fun _ _ _ tick ih => ih.tick S.flat tick)
    fun _ _ same _ ih => by rw [same]; exact ih

/-! ## The premises of a line that accesses memory -/

/-- **A load, a store or an atomic is sound** where each thread executing it has a step, its accesses clash with none of the
phase nor of the tick, no line the phase can still reach writes a byte it reads, and none of another CTA a byte it
touches. -/
theorem can_data (F : Flat T ℓ) (R : Reach T) {C : Cfg ℓ.nthreads} (h : Sound (c := c) W K C) {g : Guard Nat} {i : Instr Nat}
    (line : T.line p = some (g, i)) (data : i.mask = none) {L : List Nat} (near : ∀ v, ∀ m ∈ R.near (C.head v).pc, m ∈ L)
    (able : ∀ u, (C.st u).pc = p → Act C u g → ∃ r z, Took (ℓ.env d c u) (C.st u) i r z ∧ Fits d c C u r ∧ z.fault = false)
    (log : ∀ u, (C.st u).pc = p → Act C u g → ∀ fp k, touches (ℓ.env d c u) (read (C.st u)) i fp k →
      ∀ v fp' k', C.log v fp' k' → Compat v fp' k' u fp k)
    (beside : ∀ u v, (C.st u).pc = p → (C.st v).pc = p → Act C u g → Act C v g → ∀ fp k fp' k',
      touches (ℓ.env d c u) (read (C.st u)) i fp k → touches (ℓ.env d c v) (read (C.st v)) i fp' k' → Compat u fp k v fp' k')
    (quiet : ∀ u, (C.st u).pc = p → Act C u g → ∀ fp, touches (ℓ.env d c u) (read (C.st u)) i fp .read → ∀ l ∈ fp,
      ∀ v, v ≠ u → ∀ m ∈ L, ∀ g' j, T.line m = some (g', j) → ¬wrote (ℓ.env d c v) (valueOf (K.val c v)) j l)
    (full : ∀ u, (C.st u).pc = p → Act C u g → ∀ fp x k, touches (ℓ.env d c u) (read (C.st u)) i fp (.atom x k) → ∃ n, Holds C.mem fp n)
    (apart : ∀ u, (C.st u).pc = p → Act C u g → ∀ fp k, touches (ℓ.env d c u) (read (C.st u)) i fp k → ∀ l ∈ fp,
      ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1 ≠ c → ∀ m ∈ T.writers, ∀ g' j, T.line m = some (g', j) →
        ¬wrote (ℓ.env d t.1 t.2) (valueOf (K.val t.1 t.2)) j l) : Can d c p C := by
  refine can_line F h.good line able (by rw [data]; simp)
    (fun e => by cases i <;> simp only [ends, Bool.false_eq_true] at e; cases data)
    (fun u on act fp k tc => ⟨log u on act fp k tc, ?_, fun ⟨x, m, e⟩ => full u on act fp x m (e ▸ tc), fun l hl t ne may => ?_⟩) beside
  · rintro rfl l hl v ne may
    obtain ⟨m, g', j, hm, -, near', w'⟩ := may.where R F (K.val_of c v) (h.head v)
    exact quiet u on act fp tc l hl v ne m (near v m (near' rfl)) g' j hm w'
  · obtain ⟨m, g', j, hm, wr, -, w'⟩ := may.where R F (K.val_of t.1 t.2) (.first (K.val_of t.1 t.2))
    exact apart u on act fp k tc l hl t ne m wr g' j hm w'

/-- A load has a step that reads the machine's memory where that holds numbers. -/
theorem ld_steps {C : Cfg ℓ.nthreads} (clean : (C.st u).fault = false) {sem : Strength Rd} {w : Win} {k n : Nat}
    {xs : List Nat} {a : Src Nat} (hn : (C.st u).val (ℓ.env d c u) a = some n) {fps : List (List Loc)}
    (hf : (ℓ.env d c u).elems w k xs.length n = some fps) (full : ∀ fp ∈ fps, ∃ v, fp.length = k ∧ Holds C.mem fp v) :
    ∃ r z, Took (ℓ.env d c u) (C.st u) (.ld sem w k xs a) r z ∧ Fits d c C u r ∧ z.fault = false := by
  choose! v size hv using full
  let cs : List (Val × Nat) := fps.map fun fp => (.num (v fp), v fp)
  refine ⟨⟨[(fps.zip cs).map fun y => .acc ⟨y.1, .read sem .ret y.2.1⟩], []⟩,
    ((xs.zip cs).foldl (fun t y => t.set y.1 y.2.2) (C.st u)).adv, ⟨cs, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [Instr.step, loadStep, hn, hf, Option.bind_eq_bind, Option.bind_some]
    refine Option.bind_eq_some_iff.mpr ⟨(), (Option.guard_eq_some' _).mpr ⟨by simp [cs, elems_length hf], fun y hy => ?_⟩, rfl⟩
    obtain ⟨fp, m, rfl⟩ := List.mem_map.mp hy
    have := (hv fp m).1
    rw [size fp m] at this
    exact (Nat.mod_eq_of_lt this).symm
  · intro st m fp sem' x acc
    cases List.mem_singleton.mp m
    obtain ⟨⟨l, y⟩, hz, eq⟩ := List.mem_map.mp acc
    cases eq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    simp only [cs, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
    exact ⟨v l, by rw [← h2], hv l (List.mem_of_getElem? h1)⟩
  · intro st m l o ins hm
    cases List.mem_singleton.mp m
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hm
    cases eq
  · exact (foldl_set_fault (α := Nat × Val × Nat) (fun y => y.1) (fun y => y.2.2) _ (C.st u)).trans clean

/-- **A load is sound** where memory holds numbers at the bytes it names, no line has written them nor may write them in the
phase, and none of another CTA ever does. -/
theorem can_ld_of (F : Flat T ℓ) (R : Reach T) {C : Cfg ℓ.nthreads} (h : Sound (c := c) W K C) {g : Guard Nat} {sem : Strength Rd}
    {w : Win} {k : Nat} {xs : List Nat} {a : Src Nat} (line : T.line p = some (g, .ld sem w k xs a))
    {L : List Nat} (near : ∀ v, ∀ m ∈ R.near (C.head v).pc, m ∈ L)
    (reads : ∀ u, (C.st u).pc = p → Act C u g → ∃ fps, (ℓ.env d c u).elems w k xs.length (arg C u a) = some fps ∧
      ∀ fp ∈ fps, (∃ v, Holds C.mem fp v) ∧ ∀ l ∈ fp, (∀ v fp' k', C.log v fp' k' → l ∈ fp' → k' = .read) ∧
        ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, t ≠ (c, u) → ∀ m ∈ T.writers, (t.1 = c → m ∈ L) → ∀ g' j, T.line m = some (g', j) →
          ¬wrote (ℓ.env d t.1 t.2) (valueOf (K.val t.1 t.2)) j l) : Can d c p C := by
  choose fps hf all using reads
  have foot : ∀ u (on : (C.st u).pc = p) (act : Act C u g) {fp kd}, touches (ℓ.env d c u) (read (C.st u)) (.ld sem w k xs a) fp kd →
      kd = .read ∧ fp ∈ fps u on act := by
    rintro u on act fp kd ⟨rfl, fps', hf', m⟩
    cases hf'.symm.trans (hf u on act)
    exact ⟨rfl, m⟩
  refine can_data F R h line rfl near (fun u on act => ?_) (fun u on act fp kd tc v fp' k' hl => ?_)
    (fun u v on on' act act' fp kd fp' kd' t1 t2 => ?_) (fun u on act fp tc l hl v ne m near g' j hm w => ?_) (fun u on act fp _ _ tc => ?_)
    (fun u on act fp kd tc l hl t ne m wr g' j hm => ?_)
  · obtain ⟨n, hn⟩ := (h.good u).value (by rw [on]; exact line) (env := ℓ.env d c u) (a := a) (by simp [operands])
    have eq : arg C u a = n := F.val hn
    exact ld_steps (h.good u).1 hn (eq ▸ hf u on act) fun fp m =>
      (all u on act fp m).1.imp fun v hv => ⟨(near_elems (access_ok (Table.lineOk_of line) rfl).1 (hf u on act) fp m).2.1, hv⟩
  · obtain ⟨rfl, m⟩ := foot u on act tc
    by_cases touch : ∃ l ∈ fp', l ∈ fp
    · obtain ⟨l, m1, m2⟩ := touch
      exact .inr (.inl ⟨((all u on act fp m).2 l m2).1 v fp' k' hl m1, .inl rfl⟩)
    exact .inl fun l m1 m2 => touch ⟨l, m1, m2⟩
  · exact .inr (.inl ⟨(foot u on act t1).1, .inl (foot v on' act' t2).1⟩)
  · exact ((all u on act fp (foot u on act tc).2).2 l hl).2 (c, v) (by simpa using ne) m
      (Table.writers_mem hm (wrote_stores w)) (fun _ => near) g' j hm w
  · cases (foot u on act tc).1
  · exact ((all u on act fp (foot u on act tc).2).2 l hl).2 t (fun e => ne (by rw [e])) m wr (fun e => absurd e ne) g' j hm

/-! ## Accesses of the shared array -/

/-- An aligned access of `w` bytes at address `a` lies in the array. -/
structure InArray (T : Table d) (ℓ : KLaunch) (a w : Nat) : Prop where
  lo : T.base ≤ a
  hi : a + w ≤ T.base + T.size ℓ.dyn
  at_ : (a - T.base) % w = 0

theorem Flat.elems_some (F : Flat T ℓ) {t k m a : Nat} (h : InArray T ℓ a (k * m)) (pos : 0 < k * m) (al : T.align % (k * m) = 0) :
    (ℓ.env d c t).elems (.sp .shared) k m a = some ((List.range m).map fun i => cells c T k (a - T.base + i * k)) := by
  have lo := h.lo
  have hi := h.hi
  have at_ : (ℓ.env d c t).locate (.sp .shared) (k * m) a = some (cell c T (a - T.base)) := by
    rw [F.locate, ite_eq_left ⟨lo, by omega, al, h.at_⟩]; rfl
  simp only [Env.elems, at_]
  change (List.range m).mapM _ = _
  refine mapM_some fun i hi' => mapM_some fun j hj => ?_
  have : (i + 1) * k ≤ k * m := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hi')
  rw [Nat.succ_mul] at this
  have := List.mem_range.mp hj
  rw [F.locate, ite_eq_left ⟨by omega, by omega, Nat.mod_one _, Nat.mod_one _⟩]
  congr 2; omega

/-- Two elements of an access are one or have no common byte. -/
theorem elem_apart {k n i j : Nat} (ne : i ≠ j) : ∀ l ∈ cells c T k (n + i * k), l ∉ cells c T k (n + j * k) := by
  intro l h1 h2
  obtain ⟨x, hx, rfl⟩ := mem_cells.mp h1
  have := cell_mem.mp h2
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right _ lt
    rw [Nat.succ_mul] at this; omega
  have : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at this; omega

/-- **A load of bytes no line writes** is sound where they hold numbers from the launch on. -/
theorem can_ld_kept (F : Flat T ℓ) (R : Reach T) {C : Cfg ℓ.nthreads} (h : Sound (c := c) W K C) {g : Guard Nat} {sem : Strength Rd}
    {w : Win} {k : Nat} {xs : List Nat} {a : Src Nat} (line : T.line p = some (g, .ld sem w k xs a))
    {L : List Nat} (near : ∀ v, ∀ m ∈ R.near (C.head v).pc, m ∈ L)
    (full : ∀ u, (C.st u).pc = p → Act C u g → ∃ fps, (ℓ.env d c u).elems w k xs.length (arg C u a) = some fps ∧
      ∀ fp ∈ fps, (∀ l ∈ fp, Untouched (ℓ := ℓ) K l) ∧ ∃ v, Holds (ℓ.init d) fp v) : Can d c p C := by
  refine can_ld_of F R h line near fun u on act => ?_
  obtain ⟨fps, hf, all⟩ := full u on act
  refine ⟨fps, hf, fun fp mem => ?_⟩
  obtain ⟨un, v, hv⟩ := all fp mem
  exact ⟨⟨v, hv.1, fun j l at_ => ((h.kept l (un l (List.mem_of_getElem? at_))).1).trans (hv.2 j l at_)⟩,
    fun l hl => ⟨(h.kept l (un l hl)).2, fun t _ m wr _ => un l hl t m wr⟩⟩

/-! ## Collectives and the barrier -/

/-- A rendezvous whose instance is what the warp offers does not fail, and holds no access and no other instance. -/
private theorem meets_ok {C : Cfg ℓ.nthreads} {i : Instr Nat} {m : Src Nat} (hm : i.mask = some m)
    {n : Nat} (hn : (C.st u).val (ℓ.env d c u) m = some n) (full' : n % 2 ^ 32 = full) {x : Nat} {ok : Bool} {o : Bool}
    {rest : List (List (Ev Loc))} (all : MeetOk (C.st u) (offers ℓ d c C.st u) = true) (hok : ok = true) {s : State}
    (hs : s.fault = false) (quiet' : ∀ st ∈ rest, ∀ e ∈ st, (∀ fp sem v, e ≠ .acc ⟨fp, .read sem .ret v⟩) ∧ ∀ l o ins, e ≠ .meet l o ins) :
    ∃ r z, meetStep (ℓ.env d c u) (C.st u) i x o (offers ℓ d c C.st u, .num 0, .num 0) rest (some s) ok = some (r, z) ∧
      Fits d c C u r ∧ z.fault = false := by
  refine ⟨⟨syncEvs (ℓ.env d c u) (C.st u) x o (offers ℓ d c C.st u, .num 0, .num 0) ++ rest, []⟩,
    { s with meets := s.meets + 1 }.adv, ?_, fits_of fun st m e he => ?_, by simpa [TState.adv] using hs⟩
  · simp only [meetStep, hm, hn, all, hok, Option.bind_eq_bind, Option.bind_some, Bool.and_self, ite_true, Option.map_some,
      Option.getD_some, Option.pure_def]
    exact Option.bind_eq_some_iff.mpr ⟨(), (Option.guard_eq_some' _).mpr full', rfl⟩
  rcases List.mem_append.mp m with m | m
  · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;> aesop (add norm meetEv)
  · exact ⟨(quiet' st m e he).1, fun l o ins eq => absurd eq ((quiet' st m e he).2 l o ins)⟩

/-- A shuffle or a reduction is sound where warps stand there whole, under the full mask. -/
private theorem can_meet (F : Flat T ℓ) {C : Cfg ℓ.nthreads} (good : ∀ u, W.Good (C.st u)) {i : Instr Nat} {a m : Src Nat}
    (line : T.line p = some (none, i)) (data : offered i = some a) (hi : i.mask = some m)
    (warp : ∀ u v : Fin ℓ.nthreads, u.val / 32 = v.val / 32 → (C.st u).pc = p → (C.st v).pc = p)
    (mask : ∀ u, (C.st u).pc = p → arg C u m % 2 ^ 32 = 4294967295) : Can d c p C := by
  have none' : ∀ {env s fp k}, ¬touches env s i fp k := by cases i <;> cases data <;> exact id
  refine can_line F good line (fun u on _ => ?_) (fun _ => ⟨rfl, warp⟩)
    (fun e => by cases i <;> cases data <;> cases e) (fun _ _ _ _ _ tc => absurd tc none')
    fun _ _ _ _ _ _ _ _ _ _ tc => absurd tc none'
  have value {z} (hz : z ∈ operands i) (v) (hv : (C.st v).pc = p) := (good v).value (by rw [hv]; exact line) (env := ℓ.env d c v) hz
  have mem : a ∈ operands i ∧ m ∈ operands i := by cases i <;> cases data <;> cases hi <;> simp [operands]
  obtain ⟨na, ha⟩ := value mem.1 u on
  obtain ⟨nm, hm⟩ := value mem.2 u on
  have eq : offers ℓ d c C.st u = fun q => some ⟨p, arg C (mate u q.val) a % 2 ^ 32⟩ := offers_of F fun v hv =>
    have on := warp u v hv.symm on; offer_operand F line data on (value mem.1 v on).choose_spec
  have full' : nm % 2 ^ 32 = full := by rw [← F.val hm]; exact mask u on
  have meets {s : State} (hs : s.fault = false) := meets_ok (o := false) (x := na % 2 ^ 32) (rest := []) (ok := true) hi hm full'
    (by rw [eq]; simp [MeetOk, Offers.all, on]) rfl hs (by simp)
  cases i <;> cases data
  case shfl md x y k n m' =>
    obtain ⟨nk, hk⟩ := value (z := k) (by simp [operands]) u on
    obtain ⟨nn, hn⟩ := value (z := n) (by simp [operands]) u on
    obtain ⟨r, z, h, fits, clean⟩ := meets (s := ((C.st u).set x (arg C (mate u ((shflSrc md (ℓ.env d c u).lane nk nn).1 % 32)) a % 2 ^ 32)).set y
      (if (shflSrc md (ℓ.env d c u).lane nk nn).2 then 1 else 0)) (good u).1
    refine ⟨r, z, ⟨(offers ℓ d c C.st u, .num 0, .num 0), ?_⟩, fits, clean⟩
    simp only [Instr.step, ha, hk, hn, Option.bind_eq_bind, Option.bind_some]
    rw [← h]
    congr 1
    simp only [eq, Option.map_some]
  case redux o e x m' =>
    obtain ⟨r, z, h, fits, clean⟩ := meets (s := (C.st u).set x (reduxOf o e (offers ℓ d c C.st u))) (good u).1
    exact ⟨r, z, ⟨(offers ℓ d c C.st u, .num 0, .num 0), by
      simp only [Instr.step, ha, Option.bind_eq_bind, Option.bind_some]; exact h⟩, fits, clean⟩

/-- **A shuffle is sound** where warps stand there whole, under the full mask. -/
theorem can_shfl (F : Flat T ℓ) {C : Cfg ℓ.nthreads} (good : ∀ u, W.Good (C.st u)) {md : ShflMode} {x y : Nat}
    {a k n m : Src Nat} (line : T.line p = some (none, .shfl md x y a k n m))
    (warp : ∀ u v : Fin ℓ.nthreads, u.val / 32 = v.val / 32 → (C.st u).pc = p → (C.st v).pc = p)
    (mask : ∀ u, (C.st u).pc = p → arg C u m % 2 ^ 32 = 4294967295) : Can d c p C :=
  can_meet F good line rfl rfl warp mask

/-- **A reduction is sound** where warps stand there whole, under the full mask. -/
theorem can_redux (F : Flat T ℓ) {C : Cfg ℓ.nthreads} (good : ∀ u, W.Good (C.st u)) {o : AluOp} {e x : Nat}
    {a m : Src Nat} (line : T.line p = some (none, .redux o e x a m))
    (warp : ∀ u v : Fin ℓ.nthreads, u.val / 32 = v.val / 32 → (C.st u).pc = p → (C.st v).pc = p)
    (mask : ∀ u, (C.st u).pc = p → arg C u m % 2 ^ 32 = 4294967295) : Can d c p C :=
  can_meet F good line rfl rfl warp mask

/-- **The barrier is sound** where the whole CTA stands there. -/
theorem can_bar (F : Flat T ℓ) {C : Cfg ℓ.nthreads} (good : ∀ u, W.Good (C.st u))
    (line : T.line p = some (none, .bar (.imm 0) (.imm 0) .sync)) (all : ∀ u, (C.st u).pc = p) : Can d c p C := by
  refine can_line F good line (fun u on _ => ?_) (fun _ => ⟨rfl, fun _ v _ _ => all v⟩) (fun _ => all) (fun _ _ _ _ _ => False.elim)
    fun _ _ _ _ _ _ _ _ _ _ => False.elim
  have id0 : ∀ v, (C.st v).barId (ℓ.env d c v) (.imm 0) = some 0 := fun v => by simp [TState.barId, TState.val]
  have eq : offers ℓ d c C.st u = fun _ => some ⟨p, 0⟩ :=
    offers_of F (x := fun _ => 0) fun v _ => by rw [offer, Table.site line (all v)]; simp [id0, all v]
  have cnt : (ℓ.env d c u).barCount 0 true = some (ℓ.env d c u).ctaSize := by simp [Env.barCount]
  obtain ⟨r, z, h, fits, clean⟩ := meets_ok (o := false) (x := 0) (ok := ArgOk 0 (offers ℓ d c C.st u))
    (rest := barEvs ((ℓ.env d c u).bar 0) (0, none) 0 (ℓ.env d c u).ctaSize (weight (ℓ.env d c u)) true (.num 0) (.num 0))
    (i := (.bar (.imm 0) (.imm 0) .sync : Instr Nat)) rfl (n := full) rfl rfl (by rw [eq]; simp [MeetOk, Offers.all, on])
    (by rw [eq]; simp [ArgOk, Offers.all]) (s := C.st u) (good u).1 (by
      simp only [barEvs, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro st (rfl | rfl) e m <;> cases List.mem_singleton.mp m <;> simp)
  exact ⟨r, z, ⟨((offers ℓ d c C.st u, .num 0, .num 0), .num 0, .num 0), by
    simp only [Instr.step, id0 u, TState.val, Nat.zero_mod, BarForm.sync_waits, cnt, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    exact h⟩, fits, clean⟩

/-! ## The sweep rule, for the lines that need a word -/

/-- The lines of `[b, e)` that access memory or meet. -/
def Table.busy (T : Table d) (b e : Nat) : List Nat :=
  (List.range' b (e - b)).filter fun p => (T.line p).any fun l => !quiet l.2

/-- **The sweep rule**, with the invariant: only accesses, collectives and barriers are to be shown sound. -/
theorem Wins.run {Q : Cfg ℓ.nthreads → Prop} {n : Nat} {C0 : Cfg ℓ.nthreads} (flat : Flat T ℓ) (W : Written T) (K : Fixed T)
    (le : b ≤ e) (inside : e ≤ d.body.length) (ahead : T.ahead b e = true) (start : ∀ u, b ≤ (C0.st u).pc)
    (sound : Sound (c := c) W K C0)
    (can : ∀ C r, C b = C0 → ∀ p ∈ T.busy b e, Sweep T c b p C r → Sound (c := c) W K (C p) → (∃ u, On C p u) → Can d c p (C p))
    (rest : ∀ C r, C b = C0 → Sweep T c b e C r → Sound (c := c) W K (C e) → Wins d c Q n (C e)) : Wins d c Q (n + (e - b)) C0 := by
  refine Wins.sweep T flat le ahead start (fun C r p h0 lo S pe on => ?_) fun C r h0 S =>
    rest C r h0 S (S.sound (h0 ▸ sound) le le_rfl)
  have snd : Sound (c := c) W K (C p) := S.sound (h0 ▸ sound) lo le_rfl
  cases line : T.line p with
  | none =>
    rw [← T.at_, List.getElem?_eq_none_iff] at line
    omega
  | some l =>
    by_cases hq : quiet l.2 = true
    · exact can_quiet flat snd.good line hq
    exact can C r h0 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo, by omega⟩, by simp [line, hq]⟩) S snd on

end Lachesis.Lockstep
