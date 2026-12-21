import Proofs.Kit.Sync
import Proofs.Kit.Annot

/-!
# Kernel proofs: a thread's annotation by a checked symbolic run of its code

Every kernel proof needs each thread's invariant: what its registers hold at each line, and what each access touches
(`Annot.lean`'s `Inv`). Written by hand it is one proved lemma per line. Here it is computed and checked: a computable
check over the decoded code, proved sound once for every code, makes it one `native_decide` per kernel.

**Terms** (`Term`) name a register's value: a literal, a register's launch value (`init`: the special registers), the
thread's shared window plus an offset (`win`, a shared variable's address), a cut's variable (`var`), the number a load's element reads at an address term (`ld`, read from the memory `μ` the kernel
names), or a register computation (`op`, `AluOp.apply` where PTX leaves the value no other, `AluOp.unspec`). A term is
evaluated (`Term.eval`) in the thread's launch, the memory `μ` and a total valuation `σ` of the variables: none only
where a register's launch value is absent, a computation is left open or `μ` names nothing; a variable always has one.

**A bank** (`Bank`) gives some registers terms. It holds of a state under `σ` where every register whose term has a
value holds that value (`Bank.Holds`). The step of a line on a bank (`next`) is constant propagation,
terms in place of numbers: a register computation gives the term of its operands' terms, a load gives each destination
its element's `ld` term, any other write forgets; a guard is decided where its predicate's term is a literal, and
where it is not, the line's successors and the next line's are both taken, two at one line met on the annotation's
registers (`Ann.regs`) into a list, so no later lookup consults the two banks again. A
computed term of more than 256 nodes is forgotten (`capped`), so a register doubling itself around a loop costs nothing.
Which registers a line may write is `writes`, read off `Instr.step` once per instruction class (`step_frame`); a line
whose class it does not read fails the check.

**Facts** (`Fact`) are what a path knows that no register's term says: a guard's predicate is nonzero or zero on the
side the path takes (`sign`; a `setp`'s zero is stated as its negated comparison's nonzero, so a loop's entry test,
`k ≥ N` failing, and its back edge's, `k < N` holding, are one fact). A path learns a fact at each guard the check
does not decide (`Bank.learnt`); two paths met keep the facts both have. A fact holds where its term has a value
(`Fact.Holds`), so under the total `σ` it constrains wherever `μ` names the bytes its loads read and its open
computations have values.

**Cuts** (`Ann`, `Cut`): chosen lines, loop heads among them, each with a bank and facts over its own variables. The
check explores every path from the entry and from every cut to the next cut or the exit (`longest`); at a cut the bank
a path brings must be the cut's under a substitution of its variables (`fits`: found by untrusted matching, checked by
syntactic equality), each variable's term total (`Term.total`: a literal, a variable, a register the launch gives a
value, `ini`, or a `fixed` computation of total terms; never a load), so the matched valuation is a valuation of the
cut's; and each of the cut's facts, under the substitution, must be one of the path's.

**Soundness** (`check_sound`), once for every code: under a passing check, every state a run from the start reaches,
whose loads all read `μ`'s values (`Agree`), is described by a bank and facts the check explored there under one total
valuation, the cut's own at a cut (`Good`, `cut_holds`), or faulted. Loads enter as terms of the memory, so the
invariant is conditional on what is read: the kernel discharges `Agree` with the execution (a read of bytes nothing
writes returns their launch values, `Param.lean`'s `load_of_inits`), the step `Inv` cannot take, since a load's value
is the step's choice.

**Compared with TensorLean** (`TensorLean/TensorLean/lean/`). Its `symExecStmt_sound` (Reconstruct/StmtCert.lean:851–870)
proves the same method sound once, its registers' terms evaluated at the launch's valuation (`gridEnvV`), its
`isTotalInt` (Reconstruct/StepVal.lean:200–215) the counterpart of `Term.total`. It runs on a reconstructed `Stmt`,
gives no loop (`doWhile`, StmtCert.lean:737) and merges an `ite` by a select term only where neither branch writes
(StmtCert.lean:726–736), that its undecided guards have values a premise (`iteGuards`, StmtCert.lean:866–867). Its
footprint executor `fpExecStmtA` havocs a loop's registers or, given a hint (an iteration variable and the modified
registers' invariant terms), emits a loop condition (`SymLoopVC`, Reconstruct/FootprintCert.lean:4442–4461): the
counterpart of a cut's bank and facts, which here the proposer finds and the check decides. Its hint states the modified
registers as terms of the iteration variable (FootprintCert.lean:4240–4246); here a cut's variable stands for a counter
itself, which the cut's facts (its guards' signs) may bound but do not relate to its start or step. Its theorem is
conditional on its read footprint (StmtCert.lean:861–862, 869), as this one is on `Agree`; that its reads see the
initial memory is a hypothesis of its grid theorem (`GridReadsSeeInitial`,
PtxSem/Symbolic/MetaTheory/GridSoundVal.lean:1619–1627). This check needs no structurer (it runs on the decoded lines,
any control flow), names memory over any window, reads every instruction class of the model but `brx`, and assumes no
cluster shape (StmtCert.lean:855: `L.cluster = ⟨1, 1, 1⟩`); it lacks TensorLean's select terms, write summaries and
bridge to a whole-kernel theorem.
-/

namespace Lachesis.Sym

open Lachesis.Front

set_option linter.unusedSectionVars false

variable {R L α : Type} [DecidableEq R]

/-! ## Terms -/

/-- A register's value, symbolically; a computation's operands are a list term (`nil`, `cons`). -/
inductive Term (R : Type) where
  | lit (n : Nat)
  /-- The register's launch value (S:46520–46522). -/
  | init (r : R)
  /-- The thread's shared window plus `n` (`TState.val`'s `.shared`). -/
  | win (n : Nat)
  /-- A cut's variable. -/
  | var (x : Nat)
  /-- Element `i` of `k` bytes of a load at address `a` in window `w`: the number the memory holds there. -/
  | ld (w : Win) (k i : Nat) (a : Term R)
  /-- A register computation of the operands `as`. -/
  | op (o : AluOp) (as : Term R)
  | nil
  | cons (a as : Term R)
  deriving DecidableEq, Repr

/-- The memory a thread's loads read: the number a footprint's bytes hold, in significance order, where it names one. -/
abbrev Mem (L : Type) := List L → Option Nat

/-- The bytes element `i` of `k` bytes at address `n` reaches (`Env.elems`'). -/
def elemAt (env : Env R L) (w : Win) (k i n : Nat) : Option (List L) :=
  (List.range k).mapM fun j => env.locate w 1 (n + i * k + j)

mutual
/-- A term's value in the launch `env`, the memory `μ` and the variables' values `σ`. -/
def Term.eval (env : Env R L) (μ : Mem L) (σ : Nat → Nat) : Term R → Option Nat
  | .lit n => some n
  | .init r => env.initial r
  | .win n => some (env.window + n)
  | .var x => some (σ x)
  | .ld w k i a => (a.eval env μ σ).bind fun n => (elemAt env w k i n).bind μ
  | .op o as => (as.evals env μ σ).bind fun ns =>
      if ns.length = o.arity ∧ (o.unspec ns).isNone then some (o.apply ns) else none
  | .nil | .cons .. => none
/-- A list term's values, all or none. -/
def Term.evals (env : Env R L) (μ : Mem L) (σ : Nat → Nat) : Term R → Option (List Nat)
  | .nil => some []
  | .cons a as => (a.eval env μ σ).bind fun n => (as.evals env μ σ).map (n :: ·)
  | _ => none
end

/-- Terms as a list term. -/
def Term.list : List (Term R) → Term R
  | [] => .nil
  | t :: ts => .cons t (Term.list ts)

/-- A computation of terms, folded to a literal where its operands are literals and PTX leaves it no other value (constant
propagation). -/
def mkOp (o : AluOp) (ts : List (Term R)) : Term R :=
  match ts.mapM fun | .lit n => some n | _ => none with
  | some ns => if ns.length = o.arity ∧ (o.unspec ns).isNone then .lit (o.apply ns) else .op o (Term.list ts)
  | none => .op o (Term.list ts)

/-- A term's nodes. -/
def Term.size : Term R → Nat
  | .ld _ _ _ a => a.size + 1
  | .op _ as => as.size + 1
  | .cons a as => a.size + as.size + 1
  | _ => 1

/-- A term kept where it has at most 256 nodes, so a bank's terms stay small (a register computed from itself, doubling
at each line, would double its term); a larger one forgotten. -/
def capped (t : Term R) : Option (Term R) := if t.size ≤ 256 then some t else none

/-- An operation whose sources fix its value on every input (`AluOp.unspec` none): all but those leaving it open on
some (`div`, `rem`, a bit field, floating point, `neg` at 16 bits). -/
def fixed : AluOp → Bool
  | .div .. | .rem .. | .bfe .. | .bfi _ | .flt .. | .fcvt .. | .rs .. => false
  | .neg w => w != 16
  | _ => true

theorem unspec_fixed {o : AluOp} (h : fixed o = true) (xs : List Nat) : o.unspec xs = none := by
  cases o
  case neg w =>
    simp only [fixed, bne_iff_ne, ne_eq] at h
    unfold AluOp.unspec; split <;> simp_all [AluOp.lanes]
  all_goals simp only [fixed, Bool.false_eq_true] at h <;> simp [AluOp.unspec, AluOp.lanes]

mutual
/-- **A total term**, with a value under every valuation where the launch gives the registers `ini` theirs: a literal,
a variable, such a register's launch value, a fixed operation over total terms at its arity; never a load's element
(the memory may name nothing there). -/
def Term.total (ini : R → Bool) : Term R → Bool
  | .lit _ | .var _ | .win _ => true
  | .init r => ini r
  | .op o as => fixed o && as.totals ini == some o.arity
  | _ => false
/-- A list term's length, where its terms are total. -/
def Term.totals (ini : R → Bool) : Term R → Option Nat
  | .nil => some 0
  | .cons a as => if a.total ini then (as.totals ini).map (· + 1) else none
  | _ => none
end

/-- A substitution of terms for a cut's variables, a variable it does not name kept. -/
abbrev Subst (R : Type) := List (Nat × Term R)

def Term.subst (θ : Subst R) : Term R → Term R
  | .var x => (θ.lookup x).getD (.var x)
  | .ld w k i a => .ld w k i (a.subst θ)
  | .op o as => .op o (as.subst θ)
  | .cons a as => .cons (a.subst θ) (as.subst θ)
  | t => t

/-- Matching pattern `p` against `t`, extending `θ` (untrusted: `fits` checks what it finds). -/
def Term.pmatch (θ : Subst R) : Term R → Term R → Option (Subst R)
  | .var x, t => match θ.lookup x with
    | some u => if u = t then some θ else none
    | none => some ((x, t) :: θ)
  | .ld w k i a, .ld w' k' i' b => if w = w' ∧ k = k' ∧ i = i' then a.pmatch θ b else none
  | .op o as, .op o' bs => if o = o' then as.pmatch θ bs else none
  | .cons a as, .cons b bs => (a.pmatch θ b).bind fun θ' => as.pmatch θ' bs
  | p, t => if p = t then some θ else none

/-! ## Banks -/

/-- Registers given terms: a register's where known, none where not. -/
abbrev Bank (R : Type) := R → Option (Term R)

/-- A bank listed: a cut's, or two banks met. -/
def bankOf (C : List (R × Term R)) : Bank R := fun r => C.lookup r

theorem mem_of_lookup {β γ : Type} [DecidableEq β] {l : List (β × γ)} {a : β} {b : γ} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

namespace Bank

/-- The bank giving `d` the term `t` (forgetting it where `t` is none). -/
def learn (B : Bank R) (d : R) (t : Option (Term R)) : Bank R := fun x => if x = d then t else B x

/-- The bank forgetting registers `ds`. -/
def forget (B : Bank R) (ds : List R) : Bank R := fun x => if x ∈ ds then none else B x

/-- What two banks agree on, among the registers `rs`, listed (so a lookup in the met bank consults neither). -/
def meet (rs : List R) (B C : Bank R) : List (R × Term R) :=
  rs.filterMap fun r => (B r).bind fun t => if C r = some t then some (r, t) else none

/-- **The bank describes `s`** under `σ`: every register whose term has a value holds it. -/
def Holds (env : Env R L) (μ : Mem L) (σ : Nat → Nat) (B : Bank R) (s : TState R) : Prop :=
  ∀ r t n, B r = some t → t.eval env μ σ = some n → s.regs r = some n

/-- An operand's term (`TState.val`): a shared variable's address the window's, an address `[r+k]` of `w` bits `add.w`
of `r`'s term and `k` (`ofInt_add`). -/
def val (B : Bank R) : Src R → Option (Term R)
  | .reg r => B r
  | .imm n => some (.lit n)
  | .shared n => some (.win n)
  | .disp r w k => (B r).map fun t => mkOp (.add w) [t, .lit (ofInt w k)]

/-- Whether a guard holds, where its predicate's term is a literal (`Guard.eval`). -/
def guard (B : Bank R) : Guard R → Option Bool
  | none => some true
  | some (p, pos) => match B p with
    | some (.lit v) => some ((v != 0) == pos)
    | _ => none

/-- A load's destinations, element `j` of `k` bytes at the address term `a` each, in order; all forgotten where the
address is unknown. -/
def load (B : Bank R) (w : Win) (k : Nat) (ds : List R) : Option (Term R) → Bank R
  | some a => ds.zipIdx.foldl (fun C (d, j) => C.learn d (some (.ld w k j a))) B
  | none => B.forget ds

end Bank

/-- The bank at the entry: every register its launch value. -/
def entryBank : Bank R := fun r => some (.init r)

/-! ## Facts -/

/-- **A fact** about a path's terms that no register's term says. -/
inductive Fact (R : Type) where
  /-- The term's value is nonzero (`pos`) or zero: a guard's predicate on the side a path takes. -/
  | sign (t : Term R) (pos : Bool)
  deriving DecidableEq, Repr

def Fact.subst (θ : Subst R) : Fact R → Fact R
  | .sign t pos => .sign (t.subst θ) pos

/-- **A fact holds** under `σ` where its term has a value (under a total `σ`, where the memory names the bytes its
loads read and its computations are not left open). -/
def Fact.Holds (env : Env R L) (μ : Mem L) (σ : Nat → Nat) : Fact R → Prop
  | .sign t pos => ∀ n, t.eval env μ σ = some n → (n != 0) = pos

/-- The comparison holding where `c` fails. -/
def negCmp : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt

/-- The fact that `t`'s value is nonzero (`pos`) or zero, a `setp`'s zero stated as its negated comparison's nonzero:
a loop's entry test (`k ≥ N` failing) and its back edge's (`k < N` holding) state one fact. -/
def sign (t : Term R) (pos : Bool) : Fact R :=
  match t, pos with
  | .op (.setp c w sg) as, false => .sign (.op (.setp (negCmp c) w sg) as) true
  | t, pos => .sign t pos

/-- The facts a path learns from guard `g` holding (`b`) or failing, where its predicate has a term. -/
def Bank.learnt (B : Bank R) : Guard R → Bool → List (Fact R)
  | some (p, pos), b => ((B p).map fun t => sign t (pos == b)).toList
  | none, _ => []

/-! ## The check -/

/-- The registers a step of `i` to the next line may write; none where the checker does not read `i` so (a control
instruction, read apart by `take`, or one not read). -/
def writes : Instr R → Option (List R)
  | .alu _ d _ | .arrive _ _ d _ _ _ | .havoc _ d _ | .approx _ _ d _ | .atom _ _ _ _ d _ _
  | .test _ d _ _ _ _ | .activemask d | .mapa d _ _ | .vote _ d _ _ _ | .redux _ _ d _ _ | .clcQuery d _ _ _
  | .createPolicy d _ | .bar _ _ (.red _ d _ _) => some [d]
  | .ld _ _ _ ds _ | .ldNc _ ds _ | .unpack _ ds _ => some ds
  | .st .. | .mbInit .. | .fence _ | .bar _ _ .sync | .bar _ _ .arrive | .barWarp _ | .stmatrix .. | .cpBulk .. | .cpReduce ..
  | .groupCommit _ | .asyncWait _ | .red .. | .mbInval _ | .mbTx .. | .cpArrive .. | .tryCancel ..
  | .prefetchMap _ | .mma .. | .tcCp .. | .commit .. | .cluArrive _ | .cluWait | .tcWait _ | .setmaxnreg | .alloc ..
  | .dealloc .. | .relinquish | .cpAsync .. | .policy _ => some []
  | .tcLd _ _ ds _ _ _ | .mmaSync _ _ _ _ _ _ ds _ _ _ | .ldmatrix _ ds _ => some ds
  | .tcSt .. => some []
  | .elect d p _ | .spin _ _ _ d _ _ _ _ p _ | .casSpin _ _ _ d _ _ _ _ _ p _ | .shfl _ d p _ _ _ _ => some [d, p]
  | .waitLoop _ _ d _ _ _ body _ _ _ => some (d :: body.map fun l => l.2.1)
  | _ => none


/-- The successors of instruction `i` at line `pc` taken, in a code of `n` lines: each the next line and its bank. -/
def take (n pc : Nat) (B : Bank R) : Instr R → Option (List (Nat × Bank R))
  | .bra t => some [(t, B)]
  | .exit => some [(n, B)]
  | .trap => some []
  | .alu o d xs => some [(pc + 1, B.learn d ((xs.mapM B.val).bind fun ts => capped (mkOp o ts)))]
  | .ld _ w k ds a => some [(pc + 1, B.load w k ds (B.val a))]
  | .ldNc k ds a => some [(pc + 1, B.load (.sp .global) k ds (B.val a))]
  | i => (writes i).map fun ds => [(pc + 1, B.forget ds)]

/-- A path's successor: its line, bank and facts. -/
abbrev Succ (R : Type) := Nat × Bank R × List (Fact R)

/-- Successors with `p` added, met with one at its line (the banks met, the facts both have kept). -/
def add (rs : List R) (p : Succ R) : List (Succ R) → List (Succ R)
  | [] => [p]
  | q :: ns => if q.1 = p.1 then (q.1, bankOf (q.2.1.meet rs p.2.1), q.2.2.filter (· ∈ p.2.2)) :: ns
    else q :: add rs p ns

/-- The successors of line `pc` from bank `B` and facts `Φ`: its instruction's where its guard is known to hold, the
next line where known to fail, both where unknown, each learning the guard's fact, met on the registers `rs`; none
past the code. -/
def next (code : List (Guard R × Instr R)) (rs : List R) (pc : Nat) (B : Bank R) (Φ : List (Fact R)) :
    Option (List (Succ R)) :=
  match code[pc]? with
  | none => some []
  | some (g, i) => match B.guard g with
    | some true => (take code.length pc B i).map (·.map fun p => (p.1, p.2, Φ))
    | some false => some [(pc + 1, B, Φ)]
    | none => (take code.length pc B i).map fun ns =>
      add rs (pc + 1, B, Φ ++ B.learnt g false) (ns.map fun p => (p.1, p.2, Φ ++ B.learnt g true))

/-- **A cut**: its registers' terms and its facts, over its variables. -/
structure Cut (R : Type) where
  regs : List (R × Term R)
  facts : List (Fact R)
  deriving DecidableEq, Repr

/-- **An annotation**: cut lines, each with its cut, and the registers two paths' banks are met on. -/
structure Ann (R : Type) where
  cuts : List (Nat × Cut R)
  regs : List R
  deriving Repr

/-- The cut at line `pc`, if any. -/
def Ann.cut (A : Ann R) (pc : Nat) : Option (Cut R) := A.cuts.lookup pc

/-- A substitution under which `C`'s terms are `B`'s, if matching finds one. -/
def matchBank (C : List (R × Term R)) (B : Bank R) : Option (Subst R) :=
  C.foldlM (fun θ (r, p) => (B r).bind (p.pmatch θ)) []

/-- **`B` and `Φ` fit the cut `C`**: under the substitution matching finds, every register `C` names has in `B` its
term, every fact of `C` is one of `Φ`, and every variable's term is total (`Term.total`, the launch giving the
registers `ini` values), so a valuation of the variables gives one of the cut's. -/
def fits (ini : R → Bool) (C : Cut R) (B : Bank R) (Φ : List (Fact R)) : Bool :=
  match matchBank C.regs B with
  | some θ => θ.all (·.2.total ini) && C.regs.all (fun (r, p) => B r == some (p.subst θ)) &&
    C.facts.all fun f => Φ.contains (f.subst θ)
  | none => false

/-- **The longest path** from line `pc` with bank `B` and facts `Φ` to the exit or a cut, plus one, within `f` lines;
none where a path does not end within the fuel, a line is not read, or a path reaches a cut it does not fit. -/
def longest (code : List (Guard R × Instr R)) (ini : R → Bool) (A : Ann R) :
    Nat → Nat → Bank R → List (Fact R) → Option Nat
  | 0, _, _, _ => none
  | f + 1, pc, B, Φ => do
    let ns ← next code A.regs pc B Φ
    let bs ← ns.mapM fun p => match A.cut p.1 with
      | some C => if fits ini C p.2.1 p.2.2 then some 0 else none
      | none => longest code ini A f p.1 p.2.1 p.2.2
    pure (bs.foldr max 0 + 1)

/-- **The check**, for a launch giving the registers `ini` values: the entry fits its cut or its paths end within the
fuel `f`, and every cut's paths end within it. -/
def check (code : List (Guard R × Instr R)) (entry : Nat) (ini : R → Bool) (A : Ann R) (f : Nat) : Bool :=
  (match A.cut entry with
    | some C => fits ini C entryBank []
    | none => (longest code ini A f entry entryBank []).isSome) &&
  A.cuts.all fun (c, C) => (longest code ini A f c (bankOf C.regs) C.facts).isSome

/-! ## Soundness -/

/-! ### A step's frame -/

section Frame

variable {env : Env R L} {s s' : TState R} {r : StepOut L}

/-- The frame of a step to the next line: the registers `ds` may change, the rest stay; or a failed meeting. -/
def Frame (s s' : TState R) (ds : List R) : Prop :=
  s'.fault = true ∨ (s'.pc = s.pc + 1 ∧ ∀ x, x ∉ ds → s'.regs x = s.regs x)

theorem Frame.adv (s : TState R) (ds : List R) : Frame s s.adv ds := .inr ⟨rfl, fun _ _ => rfl⟩

theorem Frame.set (s : TState R) {d : R} {ds : List R} (hd : d ∈ ds) (n : Nat) : Frame s (s.set d n).adv ds :=
  .inr ⟨rfl, fun x hx => by simp [TState.adv, TState.set, show x ≠ d from fun h => hx (h ▸ hd)]⟩

/-- A step to the next line from `s0`, at `s`'s line and changing only `ds`. -/
theorem Frame.of {s0 : TState R} {ds : List R} (hp : s0.pc = s.pc) (hr : ∀ x, x ∉ ds → s0.regs x = s.regs x) :
    Frame s s0.adv ds :=
  .inr ⟨by simp [TState.adv, hp], fun x hx => by simpa [TState.adv] using hr x hx⟩

/-- **Registers set in turn**, each among `ds`, change only those. -/
theorem set_frame {α : Type} (k : α → R) (v : α → Nat) {ds : List R} :
    ∀ (l : List α), (∀ p ∈ l, k p ∈ ds) → ∀ s : TState R, (l.foldl (fun t p => t.set (k p) (v p)) s).pc = s.pc ∧
      ∀ x, x ∉ ds → (l.foldl (fun t p => t.set (k p) (v p)) s).regs x = s.regs x
  | [], _, s => by simp
  | p :: l, hk, s => by
    obtain ⟨h1, h2⟩ := set_frame k v l (fun q hq => hk q (List.mem_cons_of_mem _ hq)) (s.set (k p) (v p))
    refine ⟨by simpa [TState.set] using h1, fun x hx => ?_⟩
    rw [List.foldl_cons, h2 x hx]
    simp [TState.set, show x ≠ k p from fun h => hx (h ▸ hk p (List.mem_cons_self ..))]

/-- A loop body's run changes only the registers its lines write. -/
theorem runBody_frame : ∀ {b : LoopBody R} {s s1 : TState R}, runBody env s b = some s1 →
    s1.pc = s.pc ∧ ∀ x, x ∉ b.map (fun l => l.2.1) → s1.regs x = s.regs x
  | [], s, s1, h => by simp [runBody] at h; subst h; simp
  | (o, d, xs) :: b, s, s1, h => by
    simp only [runBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    obtain ⟨hp, hr⟩ := runBody_frame h
    refine ⟨by simp [hp, TState.set], fun x hx => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [hr x hx.2]; simp [TState.set, hx.1]

/-- A wait's iteration changes only its polled register and its body's. -/
theorem Frame.loop {d : R} {body : LoopBody R} {s1 : TState R} (h : iter env s d body 1 = some s1) :
    Frame s s1.adv (d :: body.map fun l => l.2.1) := by
  unfold iter at h
  obtain ⟨hp, hr⟩ := runBody_frame h
  refine .inr ⟨by simp [TState.adv, hp, TState.set], fun x hx => ?_⟩
  simp only [List.mem_cons, not_or] at hx
  simp only [TState.adv]
  rw [hr x hx.2]
  simp [TState.set, hx.1]

/-- A rendezvous step leaves its state one meeting on, or a failed meeting's. -/
theorem meetStep_frame {i : Instr R} {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))}
    {o : Option (TState R)} (h : meetStep env s i x ord mt rest o ok = some (r, s')) :
    s'.fault = true ∨ ∃ s0, o = some s0 ∧ s' = { s0 with meets := s0.meets + 1 }.adv := by
  cases o with
  | none =>
    simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, _, -, -, -, h⟩ := h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨-, rfl⟩ := h <;> simp
  | some s0 =>
    rcases meetStep_cases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inr ⟨s0, rfl, rfl⟩
    · exact .inl rfl

/-- A rendezvous whose state after the meeting is `s0`'s, `s0` at the line and changing only `ds`. -/
theorem Frame.meet {s0 : TState R} {ds : List R}
    (h : s'.fault = true ∨ ∃ s1, some s0 = some s1 ∧ s' = { s1 with meets := s1.meets + 1 }.adv)
    (hp : s0.pc = s.pc) (hr : ∀ x, x ∉ ds → s0.regs x = s.regs x) : Frame s s' ds := by
  rcases h with hf | ⟨s1, hs, rfl⟩
  · exact .inl hf
  · cases hs; exact .inr ⟨by simp [TState.adv, hp], fun x hx => by simpa [TState.adv] using hr x hx⟩

/-- An allocator instruction's step (`tcStep`) changes no register, or fails a meeting. -/
theorem tcStep_frame {i : Instr R} {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))}
    {after : List (List (Ev L))} (h : tcStep env s i x mt rest after = some (r, s')) : Frame s s' [] := by
  obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := tcStep_cases h
  · exact Frame.of rfl fun _ _ => rfl
  · exact .inl rfl

/-- A `tcgen05.ld`'s or `tcgen05.st`'s step (`tcIssue`) leaves the state it names one meeting on, or fails a meeting. -/
theorem tcIssue_frame {i : Instr R} {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access L Nat .unit)}
    {s0 : TState R} {ds : List R} (h : tcIssue env s i x mt c u s0 = some (r, s')) (hp : s0.pc = s.pc)
    (hr : ∀ x, x ∉ ds → s0.regs x = s.regs x) : Frame s s' ds := by
  rcases tcIssue_cases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Frame.of hp hr
  · exact .inl rfl

/-- **A step of an instruction `writes` reads** goes to the next line, changing only the registers it gives, or fails a
meeting. -/
theorem clcQuery_frame {d : R} {h : Src R} {ok : Nat} {fld : Option (Nat × Nat)} {c : Choice (.clcQuery d h ok fld)}
    (hs : Instr.step env s (.clcQuery d h ok fld) c = some (r, s')) : Frame s s' [d] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
  obtain ⟨_, -, hs⟩ := hs
  rcases fld with _ | ⟨_, _⟩ <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs <;>
    (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars <;> exact Frame.set s (List.mem_singleton_self _) _

theorem cpAsync_frame {dst src n : Src R} {k : Nat} {c : Choice (.cpAsync dst src k n)}
    (hs : Instr.step env s (.cpAsync dst src k n) c = some (r, s')) : Frame s s' [] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
  obtain ⟨_, -, _, -, _, -, _, -, hs⟩ := hs
  split at hs <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs <;>
    (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars <;> exact Frame.adv s _

theorem ldmatrix_frame {tr : Bool} {ds : List R} {a : Src R} {c : Choice (.ldmatrix tr ds a)}
    (hs : Instr.step env s (.ldmatrix tr ds a) c = some (r, s')) : Frame s s' ds := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, -, hs⟩ := hs
  split at hs <;> obtain ⟨_, -, hs⟩ := hs
  · exact Frame.meet (meetStep_frame hs) (set_frame Prod.fst _ _ (fun _ h => (List.of_mem_zip h).1) s).1
      (set_frame Prod.fst _ _ (fun _ h => (List.of_mem_zip h).1) s).2
  · rcases meetStep_frame hs with hf | ⟨_, h0, -⟩
    · exact .inl hf
    · cases h0

theorem step_frame {i : Instr R} {c : Choice i} {ds : List R} (hw : writes i = some ds)
    (h : Instr.step env s i c = some (r, s')) : Frame s s' ds := by
  cases i
  case clcQuery => simp only [writes, Option.some.injEq] at hw; subst hw; exact clcQuery_frame h
  case cpAsync => simp only [writes, Option.some.injEq] at hw; subst hw; exact cpAsync_frame h
  case ldmatrix => simp only [writes, Option.some.injEq] at hw; subst hw; exact ldmatrix_frame h
  case bar f =>
    cases f <;> simp only [writes, Option.some.injEq] at hw <;> subst hw <;>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.bind_some] at h <;>
      (try casesm* _ ∧ _, ∃ _, _)
    · exact Frame.meet (meetStep_frame ‹_›) rfl fun _ _ => rfl
    · exact Frame.meet (meetStep_frame ‹_›) rfl fun _ _ => rfl
    · exact Frame.meet (meetStep_frame (by assumption)) (by rfl) fun x hx => by
        simp only [List.mem_singleton] at hx; simp [TState.set, hx]
  all_goals simp only [writes, reduceCtorEq, Option.some.injEq] at hw <;> subst hw <;>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h <;> (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars
  case ld | ldNc =>
    exact Frame.of (set_frame _ _ _ (fun _ hp => (List.of_mem_zip hp).1) s).1
      (set_frame _ _ _ (fun _ hp => (List.of_mem_zip hp).1) s).2
  case alu | arrive | havoc | approx | atom | test | activemask | mapa => exact Frame.set s (List.mem_singleton_self _) _
  case createPolicy => exact .inr ⟨rfl, fun x hx => by simp_all [TState.adv, TState.set]⟩
  case st | fence | groupCommit | asyncWait | mbInit | cpReduce | cpBulk | red | mbInval | mbTx | cpArrive | tryCancel
    | prefetchMap | mma | tcCp | commit | policy => exact Frame.adv s _
  case waitLoop => exact Frame.loop ‹_›
  case barWarp | tcWait | setmaxnreg => exact Frame.meet (meetStep_frame ‹_›) rfl fun _ _ => rfl
  case alloc | dealloc | relinquish => exact tcStep_frame ‹_›
  case tcSt => exact tcIssue_frame ‹_› rfl fun _ _ => rfl
  case tcLd =>
    exact tcIssue_frame ‹_› (set_frame _ _ _ (fun _ hp => (List.of_mem_zip hp).1) s).1
      (set_frame _ _ _ (fun _ hp => (List.of_mem_zip hp).1) s).2
  case mmaSync =>
    rename_i hm
    rcases meetStep_frame hm with hf | ⟨s0, hs0, rfl⟩
    · exact .inl hf
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs0
      exact Frame.of (set_frame _ _ _ (fun _ hp => (List.of_mem_zip hp).1) s).1
        (set_frame _ _ _ (fun _ hp => (List.of_mem_zip hp).1) s).2
  case cluArrive | cluWait => exact Frame.meet (meetStep_frame ‹_›) (s0 := { s with clu := s.clu + 1 }) rfl fun _ _ => rfl
  case vote | redux | elect =>
    exact Frame.meet (meetStep_frame ‹_›) (by simp [TState.set]) fun x hx => by simp_all [TState.set]
  case spin | casSpin => exact Frame.of rfl fun x hx => by simp_all [TState.set]
  case shfl =>
    rename_i hm
    rcases meetStep_frame hm with hf | ⟨s0, hs0, rfl⟩
    · exact .inl hf
    · obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 hs0
      exact Frame.of rfl fun x hx => by simp_all [TState.set]
  case unpack =>
    exact Frame.of (set_frame _ _ _ (fun _ => List.fst_mem_of_mem_zipIdx) s).1
      (set_frame _ _ _ (fun _ => List.fst_mem_of_mem_zipIdx) s).2
  case stmatrix =>
    rename_i hm
    rcases meetStep_frame hm with hf | ⟨s0, hs0, rfl⟩
    · exact .inl hf
    · split at hs0 <;> simp at hs0
      subst hs0
      exact .inr ⟨rfl, fun _ _ => rfl⟩

theorem mapM_some_mem {α β : Type} {f : α → Option β} {l : List α} {bs : List β} (h : l.mapM f = some bs) :
    ∀ a ∈ l, ∃ b ∈ bs, f a = some b := fun a ha => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨hl, hg⟩ := mapM_getElem? h
  have hi' : i < bs.length := hl ▸ (List.getElem?_eq_some_iff.1 hi).1
  exact ⟨bs[i], List.getElem_mem hi', by simpa [hi, List.getElem?_eq_getElem hi'] using hg i⟩

theorem le_foldr_max : ∀ {bs : List Nat} {b : Nat}, b ∈ bs → b ≤ bs.foldr max 0
  | x :: bs, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

end Frame


/-- A load or `ld.global.nc` read of footprint `fp` returned the number `μ` holds there, where it holds one. -/
def Agrees (μ : Mem L) (x : Ev L) : Prop :=
  ∀ fp v n, ((∃ sem, x = .acc ⟨fp, .read sem .ret v⟩) ∨ x = .acc ⟨fp, .nc v⟩) → μ fp = some n →
    ∃ y, v = .num y ∧ n = y % 2 ^ (8 * fp.length)

/-- **Records whose loads read `μ`.** -/
def Agree (μ : Mem L) (rs : List (StepOut L)) : Prop := ∀ r ∈ rs, ∀ st ∈ r.own, ∀ x ∈ st, Agrees μ x

/-- **What the check makes of a state**: it faulted (no step follows), or some bank describes it under some valuation,
the cut's at a cut line, from which every path ends within some fuel. -/
def Good (env : Env R L) (μ : Mem L) (ini : R → Bool) (A : Ann R) (s : TState R) : Prop :=
  s.fault = true ∨ ∃ σ B Φ f, B.Holds env μ σ s ∧ (∀ g ∈ Φ, g.Holds env μ σ) ∧
    (∀ C, A.cut s.pc = some C → B = bankOf C.regs ∧ Φ = C.facts) ∧ (longest env.code ini A f s.pc B Φ).isSome

/-! ### Terms -/

theorem evals_list (env : Env R L) (μ : Mem L) (σ : Nat → Nat) :
    ∀ ts : List (Term R), (Term.list ts).evals env μ σ = ts.mapM (·.eval env μ σ)
  | [] => rfl
  | t :: ts => by
    simp only [Term.list, Term.evals, evals_list env μ σ ts, List.mapM_cons]
    cases t.eval env μ σ <;> cases ts.mapM (·.eval env μ σ) <;> rfl

theorem lits_eval : ∀ {ts : List (Term R)} {ns : List Nat}, (ts.mapM fun | .lit n => some n | _ => none) = some ns →
    ∀ (env : Env R L) μ σ, ts.mapM (·.eval env μ σ) = some ns
  | [], ns, h, _, _, _ => by simp at h; subst h; rfl
  | t :: ts, ns, h, env, μ, σ => by
    rw [List.mapM_cons] at h
    cases t <;> simp only [reduceCtorEq, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ns', h', rfl⟩ := h
    simp [List.mapM_cons, Term.eval, lits_eval h' env μ σ]

theorem eval_mkOp (env : Env R L) (μ : Mem L) (σ : Nat → Nat) (o : AluOp) (ts : List (Term R)) :
    (mkOp o ts).eval env μ σ = (Term.op o (Term.list ts)).eval env μ σ := by
  unfold mkOp
  split
  · rename_i ns h
    have he := lits_eval h env μ σ
    split_ifs with hc
    · simp [Term.eval, evals_list, he, hc.1, Option.isNone_iff_eq_none.1 hc.2]
    · rfl
  · rfl

theorem ofInt_add (w n : Nat) (k : Int) : ofInt w (n + k) = (n + ofInt w k) % 2 ^ w := by
  unfold ofInt
  have hp : (0 : Int) < 2 ^ w := by positivity
  have h1 := Int.emod_nonneg (↑n + k) hp.ne'
  have h2 := Int.emod_nonneg k hp.ne'
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg h1]
  push_cast [Int.toNat_of_nonneg h2]
  rw [Int.add_emod_emod]

/-- The valuation a substitution gives a cut's variables (0 for a term without a value: `fits` admits none). -/
def Subst.val (env : Env R L) (μ : Mem L) (σ : Nat → Nat) (θ : Subst R) (x : Nat) : Nat :=
  match θ.lookup x with
  | some u => (u.eval env μ σ).getD 0
  | none => σ x

mutual
/-- A term's value under the matched valuation is its substituted term's. -/
theorem eval_subst (env : Env R L) (μ : Mem L) (σ : Nat → Nat) (θ : Subst R)
    (hθ : ∀ x u, θ.lookup x = some u → ∃ m, u.eval env μ σ = some m) :
    ∀ (t : Term R) {n : Nat}, t.eval env μ (Subst.val env μ σ θ) = some n → (t.subst θ).eval env μ σ = some n
  | .lit _, _, h | .init _, _, h | .win _, _, h | .nil, _, h | .cons .., _, h => h
  | .var x, n, h => by
    simp only [Term.eval, Subst.val, Option.some.injEq] at h
    simp only [Term.subst]
    revert h; cases hx : θ.lookup x with
    | none => exact fun h => by simp [Term.eval, h]
    | some u => obtain ⟨m, hm⟩ := hθ x u hx; simp [hm]
  | .ld w k i a, n, h => by
    simp only [Term.subst, Term.eval, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m, hm, h⟩ := h
    exact ⟨m, eval_subst env μ σ θ hθ a hm, h⟩
  | .op o as, n, h => by
    simp only [Term.subst, Term.eval, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨ns, hns, h⟩ := h
    exact ⟨ns, evals_subst env μ σ θ hθ as hns, h⟩
theorem evals_subst (env : Env R L) (μ : Mem L) (σ : Nat → Nat) (θ : Subst R)
    (hθ : ∀ x u, θ.lookup x = some u → ∃ m, u.eval env μ σ = some m) :
    ∀ (t : Term R) {ns : List Nat}, t.evals env μ (Subst.val env μ σ θ) = some ns → (t.subst θ).evals env μ σ = some ns
  | .lit _, _, h | .init _, _, h | .win _, _, h | .var _, _, h | .ld .., _, h | .op .., _, h => by
    simp [Term.evals] at h
  | .nil, _, h => h
  | .cons a as, ns, h => by
    simp only [Term.subst, Term.evals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨m, hm, ms, hms, rfl⟩ := h
    exact ⟨m, eval_subst env μ σ θ hθ a hm, ms, evals_subst env μ σ θ hθ as hms, rfl⟩
end

mutual
/-- A total term has a value. -/
theorem eval_total (env : Env R L) (μ : Mem L) (σ : Nat → Nat) {ini : R → Bool}
    (hi : ∀ r, ini r = true → (env.initial r).isSome) : ∀ t : Term R, t.total ini = true → ∃ n, t.eval env μ σ = some n
  | .lit n, _ => ⟨n, rfl⟩
  | .win n, _ => ⟨_, rfl⟩
  | .var x, _ => ⟨σ x, rfl⟩
  | .init r, h => Option.isSome_iff_exists.1 (hi r h)
  | .op o as, h => by
    simp only [Term.total, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ns, hns, hl⟩ := evals_total env μ σ hi as h.2
    exact ⟨o.apply ns, by simp [Term.eval, hns, hl, unspec_fixed h.1]⟩
  | .ld .., h | .nil, h | .cons .., h => by simp [Term.total] at h
theorem evals_total (env : Env R L) (μ : Mem L) (σ : Nat → Nat) {ini : R → Bool}
    (hi : ∀ r, ini r = true → (env.initial r).isSome) :
    ∀ (t : Term R) {k : Nat}, t.totals ini = some k → ∃ ns, t.evals env μ σ = some ns ∧ ns.length = k
  | .nil, k, h => by simp only [Term.totals, Option.some.injEq] at h; exact ⟨[], rfl, h⟩
  | .cons a as, k, h => by
    simp only [Term.totals] at h
    split_ifs at h with ha
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨n, hn⟩ := eval_total env μ σ hi a ha
    obtain ⟨ns, hns, rfl⟩ := evals_total env μ σ hi as hk'
    exact ⟨n :: ns, by simp [Term.evals, hn, hns], rfl⟩
  | .lit _, _, h | .init _, _, h | .win _, _, h | .var _, _, h | .ld .., _, h | .op .., _, h => by
    simp [Term.totals] at h
end

/-! ### Banks -/

namespace Bank

section Holds

variable {env : Env R L} {μ : Mem L} {σ : Nat → Nat} {B : Bank R} {s : TState R}

theorem Holds.val (h : B.Holds env μ σ s) {x : Src R} {t : Term R} {n : Nat} (hx : B.val x = some t)
    (ht : t.eval env μ σ = some n) : s.val env x = some n := by
  cases x with
  | reg r => exact h r t n hx ht
  | imm _ => simp only [Bank.val, Option.some.injEq] at hx; subst hx; exact ht
  | shared _ => simp only [Bank.val, Option.some.injEq] at hx; subst hx; simpa [TState.val, Term.eval] using ht
  | disp r w k =>
    simp only [Bank.val, Option.map_eq_some_iff] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv⟩ : ∃ v, u.eval env μ σ = some v := by
      rw [eval_mkOp] at ht
      simp only [Term.eval, Term.list, Term.evals, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨_, ⟨v, hv, -⟩, -⟩ := ht
      exact ⟨v, hv⟩
    rw [eval_mkOp] at ht
    simp only [Term.eval, Term.list, Term.evals, hv, Option.bind_some, Option.map_some] at ht
    split_ifs at ht
    simp only [Option.some.injEq] at ht
    subst ht
    simp [TState.val, h r u v hu hv, ofInt_add, AluOp.apply]

theorem Holds.vals (h : B.Holds env μ σ s) : ∀ {xs : List (Src R)} {ts : List (Term R)} {ns : List Nat},
    xs.mapM B.val = some ts → ts.mapM (·.eval env μ σ) = some ns → xs.mapM (s.val env) = some ns
  | [], ts, ns, hx, ht => by simp at hx; subst hx; simp at ht; subst ht; rfl
  | x :: xs, ts, ns, hx, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨t, hxt, ts', hts', rfl⟩ := hx
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ht
    obtain ⟨n, hn, ns', hns', rfl⟩ := ht
    simp [List.mapM_cons, h.val hxt hn, h.vals hts' hns']

theorem Holds.guard (h : B.Holds env μ σ s) {g : Guard R} {b : Bool} (hg : B.guard g = some b) :
    g.eval env s = some b := by
  rcases g with _ | ⟨p, pos⟩
  · exact hg
  · simp only [Bank.guard] at hg
    split at hg
    · rename_i v hv
      simp only [Option.some.injEq] at hg; subst hg
      simp [Guard.eval, TState.val, h p _ v hv rfl]
    · simp at hg

theorem Holds.learn (h : B.Holds env μ σ s) (d : R) {t : Option (Term R)} {n : Nat}
    (ht : ∀ u m, t = some u → u.eval env μ σ = some m → m = n) : (B.learn d t).Holds env μ σ (s.set d n) := by
  intro r u m hr hu
  by_cases hrd : r = d
  · subst hrd; simp only [Bank.learn, ↓reduceIte] at hr; simp [TState.set, ht u m hr hu]
  · simp only [Bank.learn, hrd, ↓reduceIte] at hr; simp [TState.set, hrd, h r u m hr hu]

theorem Holds.forget (h : B.Holds env μ σ s) (ds : List R) {s' : TState R}
    (hf : ∀ x, x ∉ ds → s'.regs x = s.regs x) : (B.forget ds).Holds env μ σ s' := by
  intro r u m hr hu
  simp only [Bank.forget] at hr
  split_ifs at hr with hd
  rw [hf r hd]; exact h r u m hr hu

theorem meet_some {C : Bank R} {rs : List R} {r : R} {u : Term R} (h : bankOf (B.meet rs C) r = some u) :
    B r = some u ∧ C r = some u := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 (mem_of_lookup h)
  obtain ⟨t, hb, ht⟩ := Option.bind_eq_some_iff.1 ha
  split_ifs at ht with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  exact ⟨hb, hc⟩

theorem Holds.meet_left {C : Bank R} {rs : List R} (h : B.Holds env μ σ s) :
    (bankOf (B.meet rs C)).Holds env μ σ s :=
  fun r u m hr hu => h r u m (meet_some hr).1 hu

theorem Holds.meet_right {C : Bank R} {rs : List R} (h : C.Holds env μ σ s) :
    (bankOf (B.meet rs C)).Holds env μ σ s :=
  fun r u m hr hu => h r u m (meet_some hr).2 hu

theorem Holds.adv (h : B.Holds env μ σ s) : B.Holds env μ σ s.adv := h

/-- A load's destinations learnt in turn from element `j₀ + j` describe its registers set in turn, where each term's
value is the number set. -/
theorem Holds.load_fold (w : Win) (k : Nat) (a : Term R) :
    ∀ (ds : List R) (cs : List (Val × Nat)) (j₀ : Nat) (B : Bank R) (s : TState R), ds.length = cs.length →
      (∀ j d c m, ds[j]? = some d → cs[j]? = some c → (Term.ld w k (j₀ + j) a).eval env μ σ = some m → m = c.2) →
      B.Holds env μ σ s → ((ds.zipIdx j₀).foldl (fun C (d, j) => C.learn d (some (.ld w k j a))) B).Holds env μ σ
        ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s)
  | [], _, _, _, _, _, _, h => h
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, c :: cs, j₀, B, s, hl, hv, h => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    refine Bank.Holds.load_fold w k a ds cs (j₀ + 1) _ _ (by simpa using hl) (fun j d' c' m h1 h2 h3 => ?_) ?_
    · have he : j₀ + (j + 1) = j₀ + 1 + j := by omega
      exact hv (j + 1) d' c' m (by simpa using h1) (by simpa using h2) (by rw [he]; exact h3)
    · exact h.learn d fun u m hu hm => by
        simp only [Option.some.injEq] at hu; subst hu
        exact hv 0 d c m rfl rfl (by simpa using hm)

end Holds

end Bank

/-! ### Steps -/

section Sound

variable {env : Env R L} {μ : Mem L} {σ : Nat → Nat} {s s' : TState R} {r : StepOut L} {B : Bank R}

/-- `s'` is at one of the successors `ns`, whose bank describes it and whose facts hold. -/
def Covers (env : Env R L) (μ : Mem L) (σ : Nat → Nat) (ns : List (Succ R)) (s' : TState R) : Prop :=
  ∃ p ∈ ns, s'.pc = p.1 ∧ p.2.1.Holds env μ σ s' ∧ ∀ g ∈ p.2.2, g.Holds env μ σ

theorem add_covers {rs : List R} {p : Succ R} : ∀ {ns : List (Succ R)},
    Covers env μ σ ns s' ∨ (s'.pc = p.1 ∧ p.2.1.Holds env μ σ s' ∧ ∀ g ∈ p.2.2, g.Holds env μ σ) →
      Covers env μ σ (add rs p ns) s'
  | [], h => by
    rcases h with ⟨q, hq, -⟩ | h
    · simp at hq
    · exact ⟨p, by simp [add], h⟩
  | q :: ns, h => by
    unfold add
    split_ifs with hq
    · rcases h with ⟨q', hq', h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨_, List.mem_cons_self .., h1, h2.meet_left, fun g hg => h3 g (List.mem_filter.1 hg).1⟩
        · exact ⟨q', List.mem_cons_of_mem _ hq', h1, h2, h3⟩
      · exact ⟨_, List.mem_cons_self .., h1.trans hq.symm, h2.meet_right,
          fun g hg => h3 g (by simpa using (List.mem_filter.1 hg).2)⟩
    · rcases h with ⟨q', hq', h1, h2⟩ | h
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨q', List.mem_cons_self .., h1, h2⟩
        · obtain ⟨u, hu, h3⟩ := add_covers (.inl ⟨q', hq', h1, h2⟩)
          exact ⟨u, List.mem_cons_of_mem _ hu, h3⟩
      · obtain ⟨u, hu, h3⟩ := add_covers (.inr h)
        exact ⟨u, List.mem_cons_of_mem _ hu, h3⟩

/-- **A load's step** from a state the bank describes, its reads agreeing with `μ`, leaves its destinations' terms. -/
theorem load_sound {w : Win} {k : Nat} {ds : List R} {a : Src R} {cs : List (Val × Nat)} {ev : List L → Val → Ev L}
    (hev : ∀ l v n, Agrees μ (ev l v) → μ l = some n → ∃ y, v = .num y ∧ n = y % 2 ^ (8 * l.length))
    (h : loadStep env s w k ds a cs ev = some (r, s')) (ha : ∀ st ∈ r.own, ∀ x ∈ st, Agrees μ x)
    (hB : B.Holds env μ σ s) : s'.pc = s.pc + 1 ∧ (B.load w k ds (B.val a)).Holds env μ σ s' := by
  simp only [loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨n, hn, ls, hls, _, hg, rfl, rfl⟩ := h
  simp only [Option.guard_eq_some'] at hg
  obtain ⟨hlen, hld⟩ := hg
  obtain ⟨hp, hr⟩ := set_frame Prod.fst (·.2.2) (ds.zip cs) (fun _ hp => (List.of_mem_zip hp).1) s
  refine ⟨by simp [TState.adv, hp], ?_⟩
  cases hva : B.val a with
  | none => exact Bank.Holds.adv (hB.forget ds hr)
  | some τ =>
    refine Bank.Holds.adv (Bank.Holds.load_fold w k τ ds cs 0 B s hlen.symm (fun j d c m hd hc hm => ?_) hB)
    obtain ⟨v, nv⟩ := c
    simp only [Term.eval, Option.bind_eq_some_iff, Nat.zero_add] at hm
    obtain ⟨n', hn', l, hl, hμ⟩ := hm
    rw [hB.val hva hn', Option.some.injEq] at hn
    subst hn
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at hls
    obtain ⟨-, -, hls⟩ := hls
    obtain ⟨-, hlsj⟩ := mapM_getElem? hls
    have hj : j < ds.length := (List.getElem?_eq_some_iff.1 hd).1
    have hlj : ls[j]? = some l := by
      rw [← hlsj j, List.getElem?_range hj]; simpa [elemAt] using hl
    have hmem : ev l v ∈ (ls.zip cs).map fun (l, v, _) => ev l v :=
      List.mem_map.2 ⟨(l, v, nv), List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hlj, hc⟩), rfl⟩
    obtain ⟨y, rfl, rfl⟩ := hev l v m (ha _ (List.mem_singleton_self _) _ hmem) hμ
    have hk : l.length = k := by
      obtain ⟨h1, -⟩ := mapM_getElem? (show (List.range k).mapM _ = some l by simpa [elemAt] using hl)
      simpa using h1
    have := hld _ (List.mem_of_getElem? hc)
    simp only [Loaded] at this
    rw [this, hk]

/-- **An instruction's step**, from a state the bank describes, its reads agreeing with `μ`, leaves a state one of
`take`'s successors describes, or a failed meeting's. -/
theorem take_sound {i : Instr R} {c : Choice i} {ns : List (Nat × Bank R)} (h : Instr.step env s i c = some (r, s'))
    (ha : ∀ st ∈ r.own, ∀ x ∈ st, Agrees μ x) (hB : B.Holds env μ σ s)
    (ht : take env.code.length s.pc B i = some ns) : s'.fault = true ∨ ∃ p ∈ ns, s'.pc = p.1 ∧ p.2.Holds env μ σ s' := by
  cases i
  case bra | exit =>
    simp only [take, Option.some.injEq] at ht; subst ht
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inr ⟨_, List.mem_singleton_self _, rfl, hB⟩
  case trap => simp [Instr.step] at h
  case alu o d xs =>
    simp only [take, Option.some.injEq] at ht; subst ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨ys, hys, _, hg, -, rfl⟩ := h
    refine .inr ⟨_, List.mem_singleton_self _, rfl, (hB.learn d fun u m hu hm => ?_).adv⟩
    obtain ⟨ts, hts, hcap⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨-, rfl⟩ : _ ∧ mkOp o ts = u := by simpa [capped] using hcap
    rw [eval_mkOp] at hm
    simp only [Term.eval, Option.bind_eq_some_iff, evals_list] at hm
    obtain ⟨ns', hns', hm⟩ := hm
    split_ifs at hm with hc
    cases hm
    rw [hB.vals hts hns', Option.some.injEq] at hys
    subst hys
    simp only [Option.guard_eq_some', AluOp.gives, Option.isNone_iff_eq_none.1 hc.2, beq_iff_eq] at hg
    exact hg.2.symm
  case ld sem w k ds a =>
    simp only [take, Option.some.injEq] at ht; subst ht
    obtain ⟨h1, h2⟩ := load_sound (fun l v n hl hn => hl l v n (.inl ⟨sem, rfl⟩) hn) h ha hB
    exact .inr ⟨_, List.mem_singleton_self _, h1, h2⟩
  case ldNc k ds a =>
    simp only [take, Option.some.injEq] at ht; subst ht
    obtain ⟨h1, h2⟩ := load_sound (fun l v n hl hn => hl l v n (.inr rfl) hn) h ha hB
    exact .inr ⟨_, List.mem_singleton_self _, h1, h2⟩
  case' bar f => cases f
  all_goals simp only [take, writes, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at ht
  all_goals
    subst ht
    rcases step_frame rfl h with hf | ⟨hp, hr⟩
    · exact .inl hf
    · exact .inr ⟨_, List.mem_singleton_self _, hp, hB.forget _ hr⟩

theorem negCmp_on (c : Cmp) (w : Nat) (sg : Bool) (x y : Nat) : (negCmp c).on w sg x y = !c.on w sg x y := by
  cases c <;> simp only [negCmp, Cmp.on] <;> split <;> simp [Cmp.test, bne, ← decide_not]

theorem sign_holds {t : Term R} {pos : Bool} (h : (Fact.sign t pos).Holds env μ σ) : (sign t pos).Holds env μ σ := by
  unfold sign
  split
  · intro n hn
    simp only [Term.eval, Option.bind_eq_some_iff] at hn
    obtain ⟨ns, hns, hn⟩ := hn
    split_ifs at hn with hc
    obtain ⟨hl, -⟩ := hc
    match ns, hl with
    | [x, y], _ =>
      rename_i c w sg as _
      have h' := h (if c.on w sg x y then 1 else 0) (by simp [Term.eval, hns, AluOp.arity, AluOp.unspec, AluOp.lanes, AluOp.apply])
      simp only [Option.some.injEq, AluOp.apply, negCmp_on] at hn
      subst hn
      cases hcx : c.on w sg x y <;> simp_all
  · exact h

/-- A guard's fact holds where the guard's outcome is `b`. -/
theorem learnt_holds (hB : B.Holds env μ σ s) {g : Guard R} {b : Bool} (hg : g.eval env s = some b) :
    ∀ f ∈ B.learnt g b, f.Holds env μ σ := by
  intro f hf
  rcases g with _ | ⟨p, pos⟩
  · simp [Bank.learnt] at hf
  · cases hp : B p with
    | none => simp [Bank.learnt, hp] at hf
    | some t =>
      simp only [Bank.learnt, hp, Option.map_some, Option.toList_some, List.mem_singleton] at hf
      subst hf
      refine sign_holds fun n hn => ?_
      simp only [Guard.eval, TState.val, hB p t n hp hn, Option.map_some, Option.some.injEq] at hg
      subst hg
      cases (n != 0) <;> cases pos <;> rfl

/-- **A line's step**, from a state the bank describes and the facts hold of, its reads agreeing with `μ`, leaves a
state one of `next`'s successors covers, or a failed meeting's. -/
theorem next_sound {ns : List (Succ R)} {Φ : List (Fact R)} (hv : Valid env s r s')
    (ha : ∀ st ∈ r.own, ∀ x ∈ st, Agrees μ x) (hB : B.Holds env μ σ s) (hΦ : ∀ g ∈ Φ, g.Holds env μ σ) {rs : List R}
    (hn : next env.code rs s.pc B Φ = some ns) : s'.fault = true ∨ Covers env μ σ ns s' := by
  unfold Valid at hv
  unfold next at hn
  split at hv
  · rename_i g i hc
    simp only [hc] at hn
    rcases post_of_step hv with ⟨hg, c, h⟩ | ⟨hg, -, rfl⟩
    · cases hb : B.guard g with
      | none =>
        simp only [hb] at hn
        obtain ⟨ns', hns', rfl⟩ := Option.map_eq_some_iff.1 hn
        refine (take_sound h ha hB hns').imp_right fun ⟨p, hp, h1, h2⟩ => add_covers (.inl ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, h1, h2, fun f hf => ?_⟩)
        rcases List.mem_append.1 hf with hf | hf
        · exact hΦ f hf
        · exact learnt_holds hB hg f hf
      | some b =>
        rw [hB.guard hb] at hg
        cases hg
        simp only [hb] at hn
        obtain ⟨ns', hns', rfl⟩ := Option.map_eq_some_iff.1 hn
        exact (take_sound h ha hB hns').imp_right fun ⟨p, hp, h1, h2⟩ => ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, h1, h2, hΦ⟩
    · cases hb : B.guard g with
      | none =>
        simp only [hb] at hn
        obtain ⟨ns', -, rfl⟩ := Option.map_eq_some_iff.1 hn
        refine .inr (add_covers (.inr ⟨rfl, hB, fun f hf => ?_⟩))
        rcases List.mem_append.1 hf with hf | hf
        · exact hΦ f hf
        · exact learnt_holds hB hg f hf
      | some b =>
        rw [hB.guard hb] at hg
        cases hg
        simp only [hb, Option.some.injEq] at hn
        subst hn
        exact .inr ⟨_, List.mem_singleton_self _, rfl, hB, hΦ⟩
  · exact hv.elim

/-! ### Cuts -/

theorem Fact.holds_subst {θ : Subst R} (hθ : ∀ x u, θ.lookup x = some u → ∃ m, u.eval env μ σ = some m) :
    ∀ {f : Fact R}, (f.subst θ).Holds env μ σ → f.Holds env μ (Subst.val env μ σ θ)
  | .sign t _, h => fun n hn => h n (eval_subst env μ σ θ hθ t hn)

theorem matchBank_fits {ini : R → Bool} {C : Cut R} {Φ : List (Fact R)} (h : fits ini C B Φ = true) :
    ∃ θ : Subst R, (∀ x u, θ.lookup x = some u → u.total ini = true) ∧
      (∀ r p, C.regs.lookup r = some p → B r = some (p.subst θ)) ∧ ∀ f ∈ C.facts, f.subst θ ∈ Φ := by
  unfold fits at h
  split at h
  · rename_i θ _
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    refine ⟨θ, fun x u hu => h.1.1 _ (mem_of_lookup hu), fun r p hp => ?_, h.2⟩
    simpa using h.1.2 _ (mem_of_lookup hp)
  · simp at h

/-- **A bank and facts fitting a cut**, describing a state, make the cut's describe it, under the matched valuation. -/
theorem fits_holds {ini : R → Bool} (hi : ∀ r, ini r = true → (env.initial r).isSome) {C : Cut R}
    {Φ : List (Fact R)} (h : fits ini C B Φ = true) (hB : B.Holds env μ σ s) (hΦ : ∀ g ∈ Φ, g.Holds env μ σ) :
    ∃ σ', (bankOf C.regs).Holds env μ σ' s ∧ ∀ g ∈ C.facts, g.Holds env μ σ' := by
  obtain ⟨θ, ht, hθ, hf⟩ := matchBank_fits h
  have he : ∀ x u, θ.lookup x = some u → ∃ m, u.eval env μ σ = some m :=
    fun x u hu => eval_total env μ σ hi u (ht x u hu)
  exact ⟨Subst.val env μ σ θ, fun r p n hp hn => hB r _ n (hθ r p hp) (eval_subst env μ σ θ he p hn),
    fun g hg => Fact.holds_subst he (hΦ _ (hf g hg))⟩

/-- A cut's paths end, by the check. -/
theorem check_cut {ini : R → Bool} {A : Ann R} {F : Nat} {e : Nat} (hc : check env.code e ini A F = true) {c : Nat}
    {C : Cut R} (hC : A.cut c = some C) : (longest env.code ini A F c (bankOf C.regs) C.facts).isSome := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  have hm : (c, C) ∈ A.cuts := mem_of_lookup hC
  simpa using hc.2 _ hm

/-- **A successor the line's successors cover keeps `Good`**: from a good state, a state that every bank and facts
describing it, through `next`, cover (or a failed meeting). -/
theorem good_covers {ini : R → Bool} (hi : ∀ r, ini r = true → (env.initial r).isSome) {A : Ann R} {F : Nat}
    (hc : check env.code env.entry ini A F = true) (hg : Good env μ ini A s) (hf : s.fault = false)
    (hcov : ∀ σ B Φ ns, B.Holds env μ σ s → (∀ g ∈ Φ, g.Holds env μ σ) → next env.code A.regs s.pc B Φ = some ns →
      s'.fault = true ∨ Covers env μ σ ns s') : Good env μ ini A s' := by
  rcases hg with hg | ⟨σ, B, Φ, f, hB, hΦ, -, hl⟩
  · simp [hf] at hg
  cases f with
  | zero => simp [longest] at hl
  | succ f =>
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 hl
    simp only [longest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hN
    obtain ⟨ns, hns, bs, hbs, -⟩ := hN
    rcases hcov σ B Φ ns hB hΦ hns with hf | ⟨p, hp, h1, h2, h3⟩
    · exact .inl hf
    · obtain ⟨b, -, hb⟩ := mapM_some_mem hbs _ hp
      right
      cases hC : A.cut p.1 with
      | some C =>
        simp only [hC] at hb
        split_ifs at hb with hfit
        obtain ⟨σ', h', h''⟩ := fits_holds hi hfit h2 h3
        exact ⟨σ', bankOf C.regs, C.facts, F, h', h'', (fun C' hC' => by rw [h1, hC] at hC'; cases hC'; exact ⟨rfl, rfl⟩),
          by rw [h1]; exact check_cut hc hC⟩
      | none =>
        simp only [hC] at hb
        exact ⟨σ, p.2.1, p.2.2, f, h2, h3, (fun C' hC' => by rw [h1, hC] at hC'; cases hC'), by rw [h1, hb]; rfl⟩

/-- **The step keeps `Good`.** -/
theorem good_step {ini : R → Bool} (hi : ∀ r, ini r = true → (env.initial r).isSome) {A : Ann R} {F : Nat}
    (hc : check env.code env.entry ini A F = true) (hg : Good env μ ini A s) (hv : Valid env s r s')
    (ha : ∀ st ∈ r.own, ∀ x ∈ st, Agrees μ x) : Good env μ ini A s' :=
  good_covers hi hc hg (Valid.fault hv) fun _ _ _ _ hB hΦ hn => next_sound hv ha hB hΦ hn

/-- **Soundness, proved once**: under a passing check, `Good` holds of every state a run from the start reaches whose
loads read `μ`. -/
theorem check_sound {ini : R → Bool} (hi : ∀ r, ini r = true → (env.initial r).isSome) {A : Ann R} {F : Nat}
    (hc : check env.code env.entry ini A F = true) (μ : Mem L) :
    Inv env (fun s rs => Agree μ rs → Good env μ ini A s) := by
  refine ⟨fun _ => ?_, fun h hv ha => ?_⟩
  · have hs : (entryBank : Bank R).Holds env μ (fun _ => 0) env.start := fun r t n hr ht => by
      simp only [entryBank, Option.some.injEq] at hr; subst hr; exact ht
    have hc' := hc
    simp only [check, Bool.and_eq_true] at hc'
    right
    cases hC : A.cut env.entry with
    | some C =>
      simp only [hC] at hc'
      obtain ⟨σ', h', h''⟩ := fits_holds hi hc'.1 hs (fun _ h => by simp at h)
      exact ⟨σ', bankOf C.regs, C.facts, F, h', h'',
        (fun C' hC' => by rw [show env.start.pc = env.entry from rfl, hC] at hC'; cases hC'; exact ⟨rfl, rfl⟩),
        check_cut hc hC⟩
    | none =>
      simp only [hC] at hc'
      exact ⟨_, entryBank, [], F, hs, (fun _ h => by simp at h),
        (fun C' hC' => by rw [show env.start.pc = env.entry from rfl, hC] at hC'; cases hC'), hc'.1⟩
  · exact good_step hi hc (h fun x hx => ha x (List.mem_append_left _ hx)) hv
      (ha _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- **At a cut**, a reached state whose loads read `μ` is described by the cut's bank, and the cut's facts hold, under
one valuation of its variables. -/
theorem cut_holds {ini : R → Bool} (hi : ∀ r, ini r = true → (env.initial r).isSome) {A : Ann R} {F : Nat}
    (hc : check env.code env.entry ini A F = true) (μ : Mem L)
    {rs : List (StepOut L)} (g : Run env env.start rs s) (ha : Agree μ rs) (hf : s.fault = false)
    {C : Cut R} (hC : A.cut s.pc = some C) :
    ∃ σ, (bankOf C.regs).Holds env μ σ s ∧ ∀ g ∈ C.facts, g.Holds env μ σ := by
  rcases (check_sound hi hc μ).run g ha with h | ⟨σ, B, Φ, -, hB, hΦ, hcut, -⟩
  · simp [hf] at h
  · obtain ⟨rfl, rfl⟩ := hcut C hC
    exact ⟨σ, hB, hΦ⟩

/-- No path from a bank describing a state, without cuts, is shorter than a run from it. -/
theorem longest_sound {ini : R → Bool} {ms : List R} : ∀ (f : Nat) {pc : Nat} {B : Bank R} {Φ : List (Fact R)}
    {N : Nat} {s s' : TState R} {rs : List (StepOut L)}, longest env.code ini ⟨[], ms⟩ f pc B Φ = some N → s.pc = pc →
      B.Holds env (fun _ => none) σ s → (∀ g ∈ Φ, g.Holds env (fun _ => none) σ) → Run env s rs s' → rs.length ≤ N
  | _, _, _, _, _, _, _, [], _, _, _, _, _ => Nat.zero_le _
  | 0, _, _, _, _, _, _, _ :: _, hb, _, _, _, _ => by simp [longest] at hb
  | f + 1, pc, B, Φ, N, s, s', r :: rs, hb, hpc, hB, hΦ, ⟨s1, hv, hrun⟩ => by
    simp only [longest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨ns, hns, bs, hbs, rfl⟩ := hb
    subst hpc
    rcases next_sound hv (fun _ _ _ _ _ _ _ _ h => by simp at h) hB hΦ hns with hf | ⟨p, hp, h1, h2, h3⟩
    · cases rs with
      | nil => simp
      | cons r' rs =>
        obtain ⟨_, hv', -⟩ := hrun
        have := Valid.fault hv'
        simp_all
    · obtain ⟨b, hb, hfb⟩ := mapM_some_mem hbs p hp
      simp only [Ann.cut, List.lookup_nil] at hfb
      have h4 := longest_sound f hfb h1 h2 h3 hrun
      have h5 := le_foldr_max hb
      simp only [List.length_cons]
      omega

/-- **Without cuts, a bound**: no run from the start is longer than the longest path from the entry. -/
theorem longest_bound {ini : R → Bool} {ms : List R} {f N : Nat}
    (hb : longest env.code ini ⟨[], ms⟩ f env.entry entryBank [] = some N) {rs : List (StepOut L)}
    (g : Run env env.start rs s) : rs.length ≤ N :=
  longest_sound (σ := fun _ => 0) f hb rfl (fun r t n hr ht => by
    simp only [entryBank, Option.some.injEq] at hr; subst hr; exact ht) (fun _ h => by simp at h) g

end Sound

end Lachesis.Sym

namespace Lachesis.Front

/-- **A launch's threads take at most the longest path of its code** from line 0 without cuts, every register its
launch value: every thread starts there (`KLaunch.env`). -/
theorem KLaunch.runs_le {d : KDecoded} {ini : Reg → Bool} {ms : List Reg} {f N : Nat}
    (hb : Sym.longest d.body ini ⟨[], ms⟩ f 0 Sym.entryBank [] = some N)
    (ℓ : KLaunch) {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (h : (ℓ.prog d).Runs runs)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) : (runs t).length ≤ N := by
  obtain ⟨s, hs⟩ := h.1 t
  exact Sym.longest_bound hb hs

/-- The registers every launch of `d` gives a value: its special registers (`KEnv.initial`). -/
def KDecoded.inits (d : KDecoded) (r : Reg) : Bool := d.sregs[r]?.isSome

/-- **At a cut, in every thread of every launch**, a reached state whose loads read `μ` is described by the cut's bank,
and the cut's facts hold, where the annotation checks on the decoded code (`Sym.cut_holds`: every thread starts at
line 0). -/
theorem KLaunch.at_cut {d : KDecoded} {A : Sym.Ann Reg} {F : Nat} (hc : Sym.check d.body 0 d.inits A F = true)
    (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (μ : Sym.Mem Loc) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s) (ha : Sym.Agree μ rs) (hf : s.fault = false)
    {C : Sym.Cut Reg} (hC : A.cut s.pc = some C) :
    ∃ σ, (Sym.bankOf C.regs).Holds ((ℓ.prog d).env t) μ σ s ∧ ∀ g ∈ C.facts, g.Holds ((ℓ.prog d).env t) μ σ :=
  Sym.cut_holds (fun r h => by
    show (ℓ.env d t.1 t.2).initial r |>.isSome
    simpa [(ℓ.kenv d t.1 t.2).initial r, KDecoded.inits] using h) hc μ g ha hf hC

end Lachesis.Front
