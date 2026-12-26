import Front.Decode

/-!
# Reading one PTX statement

The general part of the front end, which reads PTX text straight into the model's `Instr`, written once for every entry:

* **A statement** (`Stmt.of`): its tokens (`lex`) as a guard `@p` or `@!p`, the opcode's parts and the operands (`Opd`,
  S:5569–5606, S:7731–7769).
* **The reader** `R`: an entry (`Compute.lean`, `Memory.lean`, `Async.lean`, `Table.lean`) takes its qualifiers from the
  bag the opcode gives, each by the name PTX's syntax block spells (`one`, `need`, `flag`, `ty`), then its operands in
  the syntax's order, each at the type it gives (`dst`, `src`, `mem`, `tmem`, `label`). Then `done` fails the statement
  if anything is left unread, so nothing the text says is dropped.
* **Names** (`Names`): what each name in scope stands for by its innermost declaration (`Bind`), a register with its id
  and declared type, a laid-out variable (`Front.Var`) or a call's `.param` variable (`Bind.frame`).

Some lines only reject text ptxas rejects (a register of another kind, a literal the type does not take); they add no
meaning, and could go if the claims were stated for texts ptxas accepts.
-/

namespace Lachesis.Front

/-! ## Tokens -/

/-- A token: a word (an identifier, opcode with its qualifiers, register, label or literal: `isWordChar`), a punctuation
character, a string literal. -/
inductive Tok where
  | word (s : String)
  | punct (c : Char)
  | str (s : String)
  deriving DecidableEq, Repr

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || ['_', '$', '%', '.', ':', '-'].contains c

inductive LexMode where
  | code (word : List Char)
  | line
  | block
  | str (acc : List Char)

private def pushWordRev (w : List Char) (out : List Tok) : List Tok :=
  if w.isEmpty then out else .word (String.ofList w.reverse) :: out

/-- The lexer, tail-recursive and linear: white space separates tokens, comments (`//` and non-nested `/* */`) are white
space (S:1874–1903), and a string literal is kept whole. `none` on an unclosed comment or string. -/
def lexAux : List Char → LexMode → List Tok → Option (List Tok)
  | [], .code w, out => some ((pushWordRev w out).reverse)
  | [], .line, out => some out.reverse
  | [], _, _ => none
  | '\n' :: cs, .line, out => lexAux cs (.code []) out
  | _ :: cs, .line, out => lexAux cs .line out
  | '*' :: '/' :: cs, .block, out => lexAux cs (.code []) out
  | _ :: cs, .block, out => lexAux cs .block out
  | '\\' :: c :: cs, .str acc, out => lexAux cs (.str (c :: '\\' :: acc)) out
  | '\n' :: _, .str _, _ => none
  | '"' :: cs, .str acc, out =>
      let sTok := Tok.str (String.ofList ('"' :: acc.reverse ++ ['"']))
      lexAux cs (.code []) (sTok :: out)
  | c :: cs, .str acc, out => lexAux cs (.str (c :: acc)) out
  | '/' :: '/' :: cs, .code w, out => lexAux cs .line (pushWordRev w out)
  | '/' :: '*' :: cs, .code w, out => lexAux cs .block (pushWordRev w out)
  | '"' :: cs, .code w, out => lexAux cs (.str []) (pushWordRev w out)
  | c :: cs, .code w, out =>
      if c.isWhitespace then lexAux cs (.code []) (pushWordRev w out)
      else if isWordChar c then lexAux cs (.code (c :: w)) out
      else lexAux cs (.code []) (.punct c :: pushWordRev w out)

/-- Lex raw PTX text into tokens, returning `none` on unclosed block comments or strings. -/
def lex (s : String) : Option (List Tok) := lexAux s.toList (.code []) []

/-- The value of the digits `cs` in base `b` (2, 8, 10 or 16: S:2413–2421), none where a character, lower-cased, is no
digit of the base. -/
def digits? (b : Nat) (cs : List Char) : Option Nat :=
  cs.foldlM (fun n c => (("0123456789abcdef".toList.take b).idxOf? c.toLower).map (n * b + ·)) 0

/-- A PTX integer literal's value: decimal, `0x` hexadecimal, `0` octal or `0b` binary, with an optional `-` and `U`
suffix, or `WARP_SZ` (S:2405–2428, S:2458–2460). -/
def parseIntLit? (s : String) : Option Int :=
  if s == "WARP_SZ" then some 32
  else
    let cs := s.toList
    let (neg, cs) := match cs with
      | '-' :: rest => (true, rest)
      | _ => (false, cs)
    let cs := match cs.reverse with
      | 'u' :: r | 'U' :: r => r.reverse
      | _ => cs
    let nat? : Option Nat := match cs with
      | '0' :: 'x' :: ds@(_ :: _) | '0' :: 'X' :: ds@(_ :: _) => digits? 16 ds
      | '0' :: 'b' :: ds@(_ :: _) | '0' :: 'B' :: ds@(_ :: _) => digits? 2 ds
      | '0' :: ds => digits? 8 ds
      | ds@(_ :: _) => digits? 10 ds
      | [] => none
    nat?.map fun n => if neg then -(n : Int) else (n : Int)

/-- A decimal floating-point literal's exact value (S:2440–2442): digits with an optional decimal point and an optional
exponent, at least one of the two (else it is an integer). Either number can have a leading `-`. A `+` is a separate
token (`isWordChar`). An exponent written beyond ±1000 is not read, a bound on the reader's work. -/
def decimalLit? (s : String) : Option Float.Ex := do
  let sign : List Char → Bool × List Char := fun | '-' :: cs => (true, cs) | cs => (false, cs)
  let (neg, cs) := sign s.toList
  let (man, ex) := match cs.span (fun c => c != 'e' && c != 'E') with | (m, []) => (m, none) | (m, _ :: e) => (m, some e)
  let (ip, fp) := match man.span (· != '.') with | (i, []) => (i, none) | (i, _ :: f) => (i, some f)
  guard (fp.isSome || ex.isSome)
  let decimal := fun (ds : List Char) => if ds.isEmpty then none else digits? 10 ds
  let e : Int ← match ex with
    | none => pure 0
    | some es =>
      let (sg, es) := sign es
      let k ← decimal es
      pure (if sg then -(k : Int) else k)
  guard (e.natAbs ≤ 1000)
  let m ← decimal (ip ++ fp.getD [])
  let e := e - (fp.getD []).length
  pure (if 0 ≤ e then .num neg (m * 10 ^ e.toNat) 1 0 else .num neg m (10 ^ e.natAbs) 0)

/-- An integer literal `w`. -/
def intOf (w : String) : Except String Int :=
  match parseIntLit? w with | some v => pure v | none => throw s!"`{w}`: not a number"

/-- A natural number written as a PTX integer literal. -/
def natOf (w : String) : Except String Nat := do
  let v ← intOf w
  if v ≥ 0 then pure v.toNat else throw s!"`{w}`: not a natural number"

/-! ## Statements -/

/-- An operand as written (S:5569–5606, S:7731–7769): a word (a register, a variable, a label or a literal), the sink
`_`, `!a`, `a|b`, `a+k`, a memory operand `[a]` (`[t, {…}]` for a tensor copy), a vector `{a, …}`. -/
inductive Opd
  | word (s : String) | sink | neg (a : Opd) | pipe (a b : Opd) | sum (a k : String) | mem (xs : List Opd)
  | vec (xs : List Opd) | paren (xs : List Opd)
  deriving Repr, Inhabited

/-- Operands separated by commas, and the tokens after them. One more than the number of tokens bounds the nesting and
the operands together, as each step of `go` and `opd` consumes a token. -/
def readOpds (ts : List Tok) : Option (List Opd × List Tok) := go (ts.length + 1) ts
where
  /-- One operand and the tokens after it. -/
  opd : Nat → List Tok → Option (Opd × List Tok)
    | n + 1, .punct '[' :: ts => do
      let (xs, ts) ← go n ts
      match ts with | .punct ']' :: ts => pure (.mem xs, ts) | _ => none
    | n + 1, .punct '{' :: ts => do
      let (xs, ts) ← go n ts
      match ts with | .punct '}' :: ts => pure (.vec xs, ts) | _ => none
    | n + 1, .punct '(' :: ts => do
      let (xs, ts) ← go n ts
      match ts with | .punct ')' :: ts => pure (.paren xs, ts) | _ => none
    | n + 1, .punct '!' :: ts => do let (a, ts) ← opd n ts; pure (.neg a, ts)
    | _ + 1, .word a :: .punct '+' :: .word k :: ts => pure (.sum a k, ts)
    | n + 1, .word a :: .punct '|' :: ts => do
      let (b, ts) ← opd n ts
      pure (.pipe (if a == "_" then .sink else .word a) b, ts)
    | _ + 1, .word a :: ts => pure (if a == "_" then .sink else .word a, ts)
    | _, _ => none
  go : Nat → List Tok → Option (List Opd × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (a, ts) ← opd n ts
      match ts with
      | .punct ',' :: ts => do let (as, ts) ← go n ts; pure (a :: as, ts)
      | _ => pure ([a], ts)

/-- An instruction statement: its guard (the predicate's name, `false` under `@!`, S:7735–7769), its opcode's parts
(`ld.global.u32`: `ld`, `global`, `u32`), its operands. -/
structure Stmt where
  guard : Option (String × Bool)
  op : List String
  opds : List Opd
  /-- The words of its guard and operands, in order: every name it uses. -/
  words : List String
  deriving Repr

/-- A statement from its tokens up to but excluding `;`. -/
def Stmt.of (ts : List Tok) : Option Stmt := do
  let (g, ts) := match ts with
    | .punct '@' :: .punct '!' :: .word p :: ts => (some (p, false), ts)
    | .punct '@' :: .word p :: ts => (some (p, true), ts)
    | ts => (none, ts)
  let .word op :: ts := ts | none
  let (os, []) ← if ts.isEmpty then some ([], []) else readOpds ts | none
  pure ⟨g, op.splitOn ".", os, (g.map (·.1)).toList ++ ts.filterMap fun | .word w => some w | _ => none⟩

/-! ## Special registers and scopes -/

/-- The special registers a launch fixes (`PTX.launched`), as PTX spells them, each a register of its width
(`PTX.SReg.width`) the launch initializes before the thread's first line (S:46520–46522). -/
def launchedNames : List String := PTX.launched.map (·.1)

/-- The special registers `mov` reads as any value of their widths: those PTX lets change while the thread runs, the
counters `%clock`, `%clock64` (S:47415–47463), `%globaltimer` (S:47588–47600) and `%smid` (S:46922–46924), and
`%envreg0` to `%envreg31`, "initialized by the driver prior to kernel launch", their "precise semantics … defined in the
driver documentation" (S:47565–47573).
Two reads of a `%envreg<n>` may so differ, where the driver gives it one value (D-FL, `AluOp.any`). -/
def varying : List (String × Nat) :=
  [("%clock", 32), ("%clock64", 64), ("%globaltimer", 64), ("%smid", 32)] ++
    (List.range 32).map fun i => (s!"%envreg{i}", 32)

/-- The scopes (S:7010–7043). -/
def scopes : List (String × Scope) := [("cta", .cta), ("cluster", .cluster), ("gpu", .gpu), ("sys", .sys)]

/-! ## The CUDA runtime's functions -/

/-- The CUDA runtime's device functions a program may call (`Front.call`), each declared `.extern .func` (`topsOf`),
with the lines a call reads as: none for `vprintf`, which `printf` calls, and `trap` for `__assertfail`, which a failed
`assert` calls.

Departure from PTX (premise, both): D-RT. A call runs its callee's body until `ret` (S:26458–26459), and an `.extern`
callee's body is not in the module: these two are the runtime's. The premise: `vprintf` "prints formatted output from a
kernel to a host-side output stream" (CUDA C++ Programming Guide 12.6, §7.35) and writes no memory or register the
program reads. Its result, "the number of arguments parsed" (§7.35), is never written: its return variable's bytes
are registers no line writes, so a read of them has no step (D82). Looser: its reads of the format string and the
arguments are no events, so a race on them,
or an invalid pointer among them, is not judged. Stricter: `__assertfail` "stops the kernel execution" (§7.32), as
`trap` aborts it (S:46405), but here a run reaching it is undefined (`Instr.trap`), so the program is bad where the
guide gives the stop. PTX: S:26458–26459. Basis: the guide; on B300, H200 and A100 an asserting thread never ran its
next instruction (T1135); no production kernel studied reads `vprintf`'s result. -/
def runtime : List (String × List (Instr Reg)) := [("vprintf", []), ("__assertfail", [.trap])]

/-! ## The reader -/

/-- What a name in scope stands for: a register, with its declaration's id and type (S:4283–4298); a variable as the
layout places it (`Front.Var`); or a call's frame variable, a function-scoped `.param` variable: its argument or return
variable. It is per-thread and
read-write (S:3083–3088), and PTX code "should make no assumptions about the relative locations or ordering of .param
space variables" (S:3104–3107), whose bytes the ABI passes in registers or on the stack: so it is its alignment and its
bytes, registers of their own, lowest first, which `st.param` writes (`unpack`) and `ld.param` reads (`packInto`), and which no address
names (`varNamed`). -/
inductive Bind | reg (id : Nat) (t : PTX.Ty) | var (v : Var) | frame (align : Nat) (bytes : List Reg)

/-- What a statement is read against: each name in scope, by its innermost declaration ("any variable declared within a
scope is not available outside the scope", S:26277–26280; ptxas binds registers and variables alike to the innermost
one); the launched special registers' slots; and whether the statement is guarded. -/
structure Names where
  name : String → Option Bind
  /-- A launched special register's register id (`launchedNames`), which only `mov` and `cvt` read (S:46520–46521). -/
  sreg : String → Option Nat := fun _ => none
  /-- Whether the statement read has a guard (S:7735–7769; `readStmt`), which `bra` reads to count a `bra.uni`
  (`Warned`). -/
  guarded : Bool := false
  /-- Whether the launch is one of several (`LaunchesClaim`), or a litmus file's: a `griddepcontrol.wait` and a
  `fence.proxy.alias` are lines only there. -/
  dependent : Bool := false

/-- What the statement has left unread, the registers it writes, and each set of qualifiers its form asked for (`one`),
which no reading depends on: `Tools/Corpus.lean`'s probes try every spelling of each. -/
structure Rest where
  quals : List String
  opds : List Opd
  wrote : List Reg := []
  asked : Array (List String) := #[]

abbrev R := ReaderT Names (StateT Rest DM)

/-- The first qualifier `p` reads, taken from the bag. Two of one set are read in their written order (`.dst.src` in
`cp.async.bulk.shared::cluster.shared::cta`); qualifiers of different sets are each found by their own, so
`cp.async.ca.global.shared`, which ptxas rejects for its order, is read as `.shared.global`.

Qualifiers come in any order where their position carries no meaning: PTX's syntax blocks give one order
(`ld.relaxed.scope{.ss}…`, S:17777–17787; `atom{.sem}{.scope}{.space}.op…`, S:27247), and its examples use others
(`ld.global.relaxed.sys.u32`, S:7552–7555; `atom.global.cluster.relaxed.add.u32`, S:27646). Position carries meaning only
among several qualifiers of one kind, which an entry reads from one set in their order: the types (`cvt.dtype.atype`,
S:19623; `mma`'s four, S:34113), the state spaces (`cp.async.bulk.dst.src`, S:21101) and the layouts (`mma`'s `.row.col`,
S:34113). A word that names a form of its own, as `.rs` in `cvt.rs` or `.async` in `red.async`, follows the instruction's
name, as PTX writes it (`lookupForm`). -/
def take? {α : Type} (p : String → Option α) : R (Option α) := do
  let r ← getThe Rest
  match r.quals.find? (p · |>.isSome) with
  | some q => modifyThe Rest ({ · with quals := r.quals.erase q }); pure (p q)
  | none => pure none

/-- Refused by name: a construct the model does not take, or text PTX leaves ill-formed, `what` naming it with its PTX
lines. The program is not read; `evtchk` judges it by the file's expectation (`Runner.judgeRefused`). A statement
failing otherwise (a qualifier no entry knows, a name nothing declares, a form not covered) is not read either, but is
no refusal by name (`NOTCOV`). -/
def refuse {α : Type} (what : String) : R α := throw s!"refused: {what}"

/-- Refused by name where the bag holds a qualifier satisfying `p`. -/
def refuseQ (p : String → Bool) (what : String) : R Unit := do
  if (← getThe Rest).quals.any p then refuse what

/-- Not covered (`NOTCOV`): a form of the entry's instruction the reader does not take, `readStmt` naming the
statement. -/
def uncovered {α : Type} : R α := throw "not covered"

/-- At most one qualifier of a set PTX's syntax spells (`.sem = { .relaxed, .acquire }`), each with its meaning. -/
def one {α : Type} (xs : List (String × α)) : R (Option α) := do
  modifyThe Rest fun r => { r with asked := r.asked.push (xs.map (·.1)) }
  take? (xs.lookup ·)

/-- Exactly one. -/
def need {α : Type} (what : String) (xs : List (String × α)) : R α := do
  match ← one xs with
  | some a => pure a
  | none => throw s!"no {what}, one of .{" .".intercalate (xs.map (·.1))}"

/-- Each of `qs`, the only qualifier of its set the entry takes. -/
def needs (qs : List String) : R Unit := qs.forM fun q => need q [(q, ())]

/-- An optional qualifier. -/
def flag (q : String) : R Bool := do pure (← one [(q, ())]).isSome

/-- Qualifiers `qs`, at most one present, read and given no meaning; the reader's doc, or a comment at the call, says
why, citing PTX or a departure. -/
def ignore (qs : List String) : R Unit := do
  let _ ← one (qs.map fun q => (q, ()))

/-- The instruction type and its spelling, one of `xs`: the first type qualifier (`PTX.types`) not yet read, so that two
types are read in their order (`set.CmpOp.dtype.stype`). A type outside `xs` is not covered; `xs` lists what the reader
takes, not always all PTX spells. -/
def tyNamed (xs : List String) : R (String × PTX.Ty) := do
  let (s, t) ← need "type" (PTX.types.map fun (s, t) => (s, (s, t)))
  if xs.contains s then pure (s, t)
  else throw s!"not covered: .{s}"

def ty (xs : List String) : R PTX.Ty := do pure (← tyNamed xs).2

/-- Nothing left unread, and no register written twice: "when specified as destination operand, all elements in vector
expression must be unique, otherwise behavior is undefined" (S:5683–5685). `p|q` is read the same way, since a register
holds one value. -/
def done : R Unit := do
  let r ← getThe Rest
  if let q :: _ := r.quals then throw s!"not read: .{q}"
  if !r.opds.isEmpty then throw "not read: an operand"
  if r.wrote.eraseDups.length != r.wrote.length then
    refuse "a destination register named twice (undefined, S:5683-5685)"

/-- The next operand. -/
def next : R Opd := do
  let r ← getThe Rest
  match r.opds with
  | o :: os => modifyThe Rest ({ · with opds := os }); pure o
  | [] => throw "an operand missing"

/-- The next operand, if any. -/
def next? : R (Option Opd) := do
  if (← getThe Rest).opds.isEmpty then pure none else some <$> next

/-! ## Operands -/

/-- The register named `s`, of a kind `ok` takes. -/
def regNamed (ok : PTX.Kind → Bool) (s : String) : R (Reg × PTX.Kind) := do
  match (← read).name s with
  | some (.reg id t) =>
    let k := t.kind
    -- a register of a kind the form does not take: only `ld`, `st` and `cvt` take a wider one, at a bit or integer type
    -- (S:8053–8067), which their forms read (`regWidth`); ptxas rejects the others
    if !ok k then refuse s!"{s}: a register of another kind (S:8053-8067)"
    pure (← regOf id, k)
  | _ => throw s!"{s}: no register"

/-- A destination of kind `k`: its register, or a fresh one for the sink `_` (S:7731–7733). -/
def dstOf (k : PTX.Kind) : Opd → R Reg
  | .word s => do
    let r := (← regNamed (· == k) s).1
    modifyThe Rest fun st => { st with wrote := st.wrote ++ [r] }
    pure r
  | .sink => freshReg
  | _ => throw "a destination expected"

def dst (t : PTX.Ty) : R Reg := do dstOf t.kind (← next)

/-- The width of the register an operand names, if it names one of bits. -/
def regBits (o : Opd) : R (Option Nat) := do
  match o with
  | .word s => do
    let some (.reg _ t) := (← read).name s | return none
    pure (match t.kind with | .bits w => some w | .pred => none)
  | _ => pure none

/-- The width `rw` of the registers a vector names, the first register's or else the type's; each is of the type's kind
or, for an integer or bit-size type, wider (S:8053–8067). A floating-point type in a wider bit-size register, which PTX
allows (Tables 27 and 28, S:8653–8679), is refused by name (`SURFACE.md`, Refusals by name). -/
def regWidth (t : PTX.Ty) (xs : List Opd) : R Nat := do
  let rw := (← xs.findSomeM? regBits).getD t.width
  if rw < t.width then refuse s!"ill-formed: a register of {rw} bits for a {t.width}-bit type (S:8053-8067)"
  if rw > t.width && !t.int then refuse s!"a {t.width}-bit floating-point type in a {rw}-bit register (S:8653-8679)"
  pure rw

/-- A literal's value at type `t` (S:2405–2412, S:2400–2402). An integer is taken modulo `2^w`, a negative one as its
two's complement; at `.pred`, 0 is false and any other value true. `0f` or `0d` with 8 or 16 hexadecimal digits is a 32-
or 64-bit float's bits (S:2438–2441), at a bit-size or floating-point type of its width those bits. A floating-point
literal is otherwise "converted to the appropriate floating-point size … at its use" (S:2436–2438): a decimal one
(`decimalLit?`), or a `0d` one at `.f32`, is its value's bits where the type holds the value exactly, so that no
conversion rounds it (its roundings toward −∞ and toward +∞ agree). One that would round, as PTX names no rounding, a
NaN, or one at a type not floating-point, is refused, and so is a `0f` one at a floating-point type of another width,
which ptxas 13.3 does not convert for `sm_103a`: at `.f64` it extends the 32 bits, with zeros in `mov` and `add` and
with the sign in `mma.sync`'s C, and at `.f16` it rejects every floating-point literal. -/
def litAt (t : PTX.Ty) (s : String) : Option (Except String Nat) :=
  let hex := fun (n : Nat) (cs : List Char) => if cs.length == n then digits? 16 cs else none
  match parseIntLit? s, s.toList with
  | some v, _ =>
    if t matches .f .. then some (.error s!"{s}: an integer literal at a floating-point type") else
    some (.ok (match t.kind with | .pred => if v = 0 then 0 else 1 | .bits w => ofInt w v))
  | none, '0' :: c :: cs =>
    let w := if c == 'f' || c == 'F' then 32 else if c == 'd' || c == 'D' then 64 else 0
    if w == 0 then (decimalLit? s).map exactAt else (hex (w / 4) cs).map fun n =>
      if t.kind == .bits w && (t matches .b _ || t matches .f _ 1) then .ok n
      else if w == 32 && t matches .f .. then
        .error s!"refused: {s}: a 0f literal at a floating-point type of another width, which ptxas extends, not converts (S:2433-2442)"
      else exactAt ((if w == 32 then Float.f32 else Float.f64).ex false n)
  | none, _ => (decimalLit? s).map exactAt
where
  exactAt (x : Float.Ex) : Except String Nat :=
    let exact := match t with
      | .f f 1 => (f.round .rm false false x).filter fun a => f.round .rp false false x == some a
      | _ => none
    match exact with
    | some a => .ok a
    | none => .error s!"refused: {s}: a floating-point literal its type does not hold exactly (converted, S:2433-2442)"

/-- A constant offset `k` added to an address, a signed 32-bit integer (S:5588–5595): `[a+k]`, and `mov`'s and `cvta`'s
`var+imm` (S:17009, S:19543). -/
def disp (k : Int) : R Int := do
  if k < -2 ^ 31 || k ≥ 2 ^ 31 then refuse "an address offset outside the signed 32-bit range (S:5588–5595)"
  pure k

/-- Variable `v`'s address plus `k`: a shared one's in the executing CTA's window, any other's an immediate. Not
covered: `k` below 0. Refused: `k` of `2^18` or more, past the variable's slot, where the address could name the next
variable (D-LAY, `Vars.of`; S:5592–5595, S:19571–19573; T1010, T1011). -/
def varAt (v : Var) (k : Int) : R (Src Reg) := do
  let k ← disp k
  if k < 0 then throw s!"a negative offset from {v.name}"
  if k ≥ slotSize then
    refuse s!"an offset of 2^18 or more from {v.name} (D-LAY, S:5592–5595, S:19571–19573; T1010, T1011)"
  let n := v.base + k.toNat
  pure (if v.space == .shared then .shared n else .imm n)

/-- The variable named `s`. -/
def varNamed (s : String) : R Var := do
  match (← read).name s with
  | some (.var v) => pure v
  | some (.frame ..) =>
    refuse s!"the address of {s}, a call's .param variable (S:3104-3107)"
  | _ => throw s!"{s}: no variable"

/-- A source at type `t` (S:5569–5606): a register of its kind, a literal (`litAt`), a variable's address `x` or
`x+k`. Refused: a `.global` one's, of 64 bits, at a narrower type, of which PTX does not say what `mov.u32`
keeps (S:17075). -/
def srcOf (t : PTX.Ty) : Opd → R (Src Reg)
  | .word s => do
    match (← read).name s, litAt t s with
    | some (.reg ..), _ => pure (.reg (← regNamed (· == t.kind) s).1)
    | some _, _ => addr (← varNamed s) 0
    | none, some (.ok n) => pure (.imm n)
    | none, some (.error e) => throw e
    | none, none => throw s!"{s}: no variable or register"
  | .sum s k => do addr (← varNamed s) (← liftExcept (intOf k))
  | _ => throw "a source expected"
where
  addr (v : Var) (k : Int) : R (Src Reg) := do
    if v.space == .global && t.width < 64 then refuse s!"the address of {v.name} at {t.width} bits (S:17075)"
    varAt v k

def src (t : PTX.Ty) : R (Src Reg) := do srcOf t (← next)

/-- An operand's integer literal, unconverted: an operand whose reader checks its value (a membermask, `natLit?`'s). -/
def rawLit? : Opd → Option Int
  | .word s => parseIntLit? s
  | _ => none

/-- A literal read as a count, a size or an offset (an mbarrier count, S:29127–29130; `cp.async`'s size, S:20878–20879;
`wait_group`'s `N`, S:21034, S:23081; `setmaxnreg`'s count, S:46459–46460; a half-split offset, S:41756–41757);
its reader checks its range. None for an operand that is no literal. A negative one is
refused. -/
def natLit? (o : Opd) : R (Option Nat) := do
  let some v := rawLit? o | pure none
  if v < 0 then refuse "a negative immediate count, size or offset"
  pure (some v.toNat)

/-- A predicate source with its `!` (S:7735–7769): the register's value, or a literal's (ptxas 13.0 takes `1` and `0` in
`vote.sync` and `barrier.cta.red`), and whether it is negated. -/
def predSrcOf : Opd → R (Src Reg × Bool)
  | .neg a => do pure (← srcOf .pred a, true)
  | a => do pure (← srcOf .pred a, false)

def predSrc : R (Src Reg × Bool) := do predSrcOf (← next)

/-- A predicate source `c`, negated where `neg` (`predSrcOf`), taken into the fresh register `r`: `c`, or its
complement (S:7735–7769). -/
def predInto (r : Reg) (c : Src Reg) (neg : Bool) : Instr Reg := .alu (.xor 1) r [c, .imm (if neg then 1 else 0)]

/-- One of the spellings `xs`, as written. -/
def oneOf (xs : List String) : R (Option String) := one (xs.map fun x => (x, x))

/-- Whether variable `v` lies in the window `w` an instruction's state space names: its own space's, a shared variable
the cluster's window too, a global one the generic window. -/
def holds (w : Win) (v : Var) : Bool :=
  match w with
  | .sp s => v.space == s
  | .generic => v.space == .global
  | .cluster => v.space == .shared

/-- A bracketed address `[a]` or `[a+k]` (S:5569–5606): the name `a` and the offset `k`, 0 for `[a]`; `what` names the
operand expected. -/
def addrOf (what : String) : Opd → R (String × Int)
  | .mem [.word s] => pure (s, 0)
  | .mem [.sum s k] => do pure (s, ← liftExcept (intOf k))
  | _ => throw s!"{what} expected"

/-- A memory operand `[a]` or `[a+k]` in window `w` (S:5569–5661): a 32- or 64-bit register's value plus `k` at its
width (`Src.disp`), or a variable's address plus `k`, the variable in `w` (`holds`). Refused by name: an address register
of another width, which PTX allows (S:5569–5606) without saying how it extends to the module's address size
(S:48415–48426); ptxas 13.3 takes a 16-bit one with a warning. -/
def memOf (w : Win) (o : Opd) : R (Src Reg) := do
  let (s, k) ← addrOf "an address" o
  if let some (.reg id t) := (← read).name s then
    if let .bits rw := t.kind then
      if rw != 32 && rw != 64 then
        refuse s!"{s}, an address register of {rw} bits, whose extension to an address PTX leaves unsaid (S:5569-5606, S:48415-48426; ptxas 13.3 warns)"
      let r ← regOf id
      let k ← disp k
      return .disp r rw k
  let v ← varNamed s
  if !holds w v then throw s!"an access of {v.name} in another state space"
  varAt v k

def mem (w : Win) : R (Src Reg) := do memOf w (← next)

/-- The generic window of state space `s` as the executing CTA reads it (`genericWindow`): where the window begins in the
space and in the generic space, its size, and the lines that compute the size; none for `.global`, which has no window:
the generic addresses outside the windows are its own (S:5657–5658). `own` is the executing CTA's part of the cluster's
shared window (`.shared::cta`, `Src.shared`; S:3285–3286); else `.shared`'s window is the cluster's: one CTA's part for
each of its `%cluster_nctarank` CTAs (S:47253–47254), read at the step, since the launch, not the text, gives the cluster
(`KLaunch.cluster`; `launchedUsedOf` gives the register its slot). -/
def windowOf (s : Space) (own : Bool) : R (Option (Src Reg × Src Reg × Src Reg × List (Instr Reg))) := do
  let some (b, z) := genericWindow 1 s | pure none
  if own then return some (Src.shared 0, Src.shared b, .imm z, [])
  if s != .shared then return some (.imm 0, .imm b, .imm z, [])
  let some k := (← read).sreg "%cluster_nctarank" |
    throw "a .shared::cluster window with no %cluster_nctarank slot (launchedUsedOf)"
  let n ← freshReg
  pure (some (.imm 0, .imm b, .reg n, [.alu (.mulLo 64) n [.reg (← regOf k), .imm z]]))

/-- The lines of `cvta` and `cvta.to` (S:19528–19614) setting a destination to the 64-bit address `a` converted from a
state space's window `win` (`windowOf`) to its generic window, `toS` the reverse: `a`'s offset in the one at the same
offset in the other (S:5658–5661). With no window (`.global`), `a` itself, an address of another space included, which no
`.global` access reaches. For an `a` outside the window, `cvta.to`'s
"resulting address is undefined" (S:19565–19568): any 64-bit number, as a zero divisor's quotient is (`AluOp.unspec`), so
the last line divides the address by whether `a` is inside, 1 or 0. `cvta` itself, whose behavior PTX then leaves
undefined for `.shared` and `.param` (S:19571–19577), gives all ones, an address that names no byte, no map and no CTA's
window. -/
def cvtaInto (toS : Bool) (win : Option (Src Reg × Src Reg × Src Reg × List (Instr Reg))) (a : Src Reg) :
    R (Reg → List (Instr Reg)) := do
  let some (space, generic, size, sized) := win | pure fun d => [.alu .mov d [a]]
  let (o, p) := if toS then (generic, space) else (space, generic)
  let (off, inside, res) := (← freshReg, ← freshReg, ← freshReg)
  pure fun d => sized ++ [.alu (.sub 64) off [a, o], .alu (.setp .lt 64 false) inside [.reg off, size],
    .alu (.add 64) res [.reg off, p], if toS then .alu (.div 64 false) d [.reg res, .reg inside] else
      .alu .selp d [.reg res, .imm (2 ^ 64 - 1), .reg inside]]

/-- The bytes, from byte `k` on, of the call's frame variable (`Bind.frame`) an address `[x]` (from byte 0) or `[x+k]`
names (S:5580–5594), and the alignment that the variable's gives byte `k`; none where it names none, or there is no
operand. -/
def frameAt? : Option Opd → R (Option (Nat × List Reg))
  | some (.mem [.word s]) => named s 0
  | some (.mem [.sum s k]) => do named s (← liftExcept (intOf k))
  | _ => pure none
where
  named (s : String) (k : Int) : R (Option (Nat × List Reg)) := do
    let some (.frame al bs) := (← read).name s | return none
    if k < 0 then throw s!"a negative offset in {s}"
    pure (some (al.gcd k.toNat, bs.drop k.toNat))

/-- The lines setting `d` to the `w`-bit sources `xs`, the first lowest, as `mov`'s pack does (S:17107–17125): the
first, then each next one above those before it (`AluOp.pack`). -/
def packInto (w : Nat) (d : Reg) : List (Src Reg) → List (Instr Reg)
  | [] => []
  | x :: xs => .alu .mov d [x] :: xs.zipIdx.map fun (c, i) => .alu (.pack (w * (i + 1))) d [.reg d, c]

/-- A Tensor Memory address `[t+k]` (S:38627–38641): a 32-bit register and `k` as a 32-bit pattern. -/
def tmemOf (o : Opd) : R (Src Reg × Nat) := do
  let (s, k) ← addrOf "a Tensor Memory address" o
  let (r, _) ← regNamed (· == .bits 32) s
  let k ← disp k
  pure (.reg r, ofInt 32 k)

def tmem : R (Src Reg × Nat) := do tmemOf (← next)

/-- A vector of `n` operands (`{a, …}`, S:5683–5691); a single operand is read as itself or as `{a}`.

A scalar `ld` or `st` takes `{a}` too, where PTX's vectors have two, four or eight elements (S:17802): it can mean only
`a`, and ptxas takes both forms (T137, T5006). `st` takes a literal source, as PTX's examples do (`st.global.relaxed.sys.u32 [x], 1`,
S:7552; S:7590, S:27217, S:45091), though its text asks for a register (S:18435). -/
def vecOf (n : Nat) : Opd → R (List Opd)
  | .vec xs => if xs.length == n then pure xs else throw s!"a vector of {xs.length}, not {n}"
  | a => if n == 1 then pure [a] else throw "a vector expected"

/-- `min` or `max` (`hi`) of the sources `xs` into `d`, for each of the `k` elements of format `f` (`Float.Arith.pick`);
under `.abs` of the sources' absolute values (S:12409, S:12541–12542), taken into fresh registers. -/
def pickOf (hi nan ftz abs : Bool) (f : Float.Fmt) (k : Nat) (d : Reg) (xs : List (Src Reg)) : R (List (Instr Reg)) := do
  let pick := fun ys => Instr.alu (.flt (.pick hi nan xs.length) f k .rn ftz false) d ys
  if !abs then return [pick xs]
  let ys ← xs.mapM fun x => do pure (← freshReg, x)
  pure ((ys.map fun (y, x) => .alu (.flt .abs f k .rn ftz false) y [x]) ++ [pick (ys.map (.reg ·.1))])

/-- A source that may be a launched special register (`Names.sreg`; `mov` and `cvt` read them, S:46520–46521), read
at its own width (`PTX.SReg.width`; ptxas: "Arguments mismatch"). Not read: the legacy narrower reads of `%tid` and
`%gridid` (S:46623–46625, S:46999–47000). -/
def srcS (t : PTX.Ty) (o : Opd) : R (Src Reg) := do
  if let .word s := o then
    if let some id := (← read).sreg s then
      if let some r := PTX.launched.lookup s then
        if r.width != t.width then throw s!"{s} is read at {r.width} bits"
      return .reg (← regOf id)
  srcOf t o

/-- A membermask is a 32-bit integer (`shfl.sync` S:17328, `bar.warp.sync` S:26856, `vote.sync` S:28386, `redux.sync`
S:28563, `elect.sync` S:28685): a `.b32`, `.u32` or `.s32` register read at the step, or a signed or unsigned 32-bit
integer literal. A literal is converted to 32 bits (S:2409–2412), so `-1` is every lane (ptxas 13.3 converts a wider
one alike). -/
def maskOpd (o : Opd) : R (Src Reg) := do
  if let some v := rawLit? o then
    return .imm (ofInt 32 v)
  else if let .word s := o then
    if let some (.reg id t) := (← read).name s then
      if t.int && t.width == 32 then return .reg (← regOf id)
  refuse "a membermask other than a 32-bit integer (S:17328, S:26856, S:28386, S:28563, S:28685)"

/-- A label (S:26330–26370). -/
def label : R String := do
  let .word s ← next | throw "a label expected"
  pure s

/-! ## Lines -/

/-- What a statement reads as: the lines the thread runs (an instruction with the lines it needs before and after it),
a branch to a label or through a `.branchtargets` table (S:26343–26406), resolved where the program's labels are
placed, an mbarrier query with its `.sem.scope` (S:29945–29951), whose meaning is its loop's (`Loop.lean`), after the
register lines `ls` computing its address. -/
inductive Out
  | ins (is : List (Instr Reg))
  | bra (l : String)
  | brx (idx : Reg) (table : String)
  | query (ls : List (Instr Reg)) (o : Rd) (sc : Scope) (d : Reg) (a : Src Reg) (ph : Phase) (par : Src Reg)
      (hint : Option (Src Reg))
  deriving Repr

/-- An instruction form: reads its qualifiers and operands and gives the lines. -/
abbrev Form := R Out

/-- The form a statement's opcode names: the longest name in the table its opcode's parts begin with, its remaining
parts the qualifier bag. -/
def lookupForm (table : List (String × Form)) (op : List String) : Option (Form × List String) :=
  let hits := table.filterMap fun (k, f) =>
    let ks := k.splitOn "."
    if op.take ks.length == ks then some (ks.length, f) else none
  match hits.foldl (fun b h => if b.all (·.1 < h.1) then some h else b) none with
  | some (n, f) => some (f, op.drop n)
  | none => none

/-- A statement read: its guard (S:7735–7769) and what its entry reads, with nothing left unread. A predicated statement
that lowers to no instruction is refused by name (`SURFACE.md`, Refusals by name): its guard reads its predicate
register (S:7742–7745), which no line would read. So is one whose lowering writes its guard's register on a line
before its last (an ALU line, the only kind a lowering writes a predicate with before its last): every line reads the
guard, which PTX reads once (S:7741–7745), so a later line would not run.

A statement with `.L2::cache_hint` names its 64-bit `cache_policy` in its last operand, in each instruction the table
reads that PTX gives the qualifier (`ld` S:17922–17930, `ld.global.nc` S:18158–18166, `st` S:18412–18420, `cp.async`
S:20925–20930, `cp.async.bulk` S:21299–21307, `cp.reduce.async.bulk` S:21591–21596, `cp.async.bulk.tensor`
S:22481–22486, `cp.reduce.async.bulk.tensor` S:22742–22747, `cp.async.bulk.prefetch.tensor` S:22812–22814,
S:22915–22920, `atom` S:27522–27531, `red` S:27925–27934). The rest is
read as the statement without the hint, after a line that checks the policy (`Instr.policy`, D-POL). -/
def readStmt (table : List (String × Form)) (E : Names) (st : Stmt) : DM (Guard Reg × Out × Rest) := do
  let op := ".".intercalate st.op
  let some (f, qs) := lookupForm table st.op | throw s!"not in the table: {op}"
  let hinted := qs.contains "L2::cache_hint"
  let g : Guard Reg ← match st.guard with
    | some (p, pos) => do pure (some ((← ((regNamed (· == .pred) p).run E).run' { quals := [], opds := [] }).1, pos))
    | none => pure none
  let read : R Out := do
    let o ← f
    done
    if !hinted then return o
    let .ins is := o | throw "a cache_policy on an instruction that lowers to no line of its own"
    let some p := st.opds.getLast? | throw "a cache_policy expected"
    pure (.ins (.policy (← srcOf (.b 64) p) :: is))
  let (o, r) ← tryCatch ((read.run { E with guarded := st.guard.isSome }).run
      { quals := qs.erase "L2::cache_hint",
        opds := if hinted then st.opds.dropLast else st.opds }) fun e =>
    throw s!"{e}: `{op}`"
  match g, o with
  | some _, .ins [] =>
    throw s!"refused: a predicated statement that lowers to no instruction (its guard reads its predicate, S:7742-7745): `{op}`"
  | some (p, _), .ins is =>
    if is.dropLast.any fun | .alu _ d _ => d == p | _ => false then
      throw s!"refused: a predicated statement writing its guard before another destination (the guard is read once, S:7741-7745): `{op}`"
    else pure (g, o, r)
  | _, _ => pure (g, o, r)

end Lachesis.Front
