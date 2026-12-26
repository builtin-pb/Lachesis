import Tools.Search

/-!
# One run of one cluster

`evtchk` searches the runs of a program of a few lines. A kernel at a launch has too many threads and lines for a search, but whether the model can execute it at all is a smaller question: is there a step at every line that a run comes to? This module walks one cluster of a launch along one schedule and stops at the first line that has none, that fails, or that does what the model calls undefined. A claim may pass every other check and be false because of one such line.

Each line is executed by the model's own step (`step`, `Model/Step.lean`) on the program of the launch (`KLaunch.env`, `KLaunch.init`), told what memory holds. What is here is what the model leaves to an execution: the schedule, each read's source and each pick. The threads run in turn, each until it must wait; a read takes the last write; a unit's work is done at its issue; a meeting's lanes learn each other's offers once all have offered. So every run found is one of the program's, but for the order its reads need (races and causality are not judged), and a line it stops at is one a run comes to. It is untrusted, and that it finds nothing says nothing of another schedule, launch or answer.
-/

namespace Lachesis.Walk
open Lachesis Lachesis.Front

/-! ## Memory -/

/-- The number whose slices of `w` bits are `xs[a:b]`, the least significant first. -/
partial def join (w : Nat) (xs : Array Nat) (a b : Nat) : Nat :=
  if b ≤ a + 8 then Id.run do
    let mut n := 0
    for i in [0:b - a] do n := n * 2 ^ w + xs[b - 1 - i]!
    n
  else let m := (a + b) / 2; join w xs a m + (join w xs m b) <<< (w * (m - a))

/-- The first `k` slices of `w` bits of `n`, after `acc`. -/
partial def split (w n k : Nat) (acc : Array Nat) : Array Nat :=
  if k ≤ 8 then Id.run do
    let mut n := n
    let mut acc := acc
    for _ in [0:k] do acc := acc.push (n % 2 ^ w); n := n >>> w
    acc
  else let m := k / 2; split w (n >>> (w * m)) (k - m) (split w (n % 2 ^ (w * m)) m acc)

/-- A thread's place in its line: what the line was told, how many of its events are done, its warp's instance, the response its request gets, and the meeting it has offered at, with its number of lanes. -/
structure Pend where
  known : Slots := {}
  done : Nat := 0
  ins : Option Offers := none
  response : Option Nat := none
  meet : Option (Loc × Nat) := none
  last : Nat := 0

/-- What a thread is doing. -/
inductive Status
  | runs
  | meets (l : Loc) (n : Nat)
  | waits (fp : List Loc) (c : Cond)
  | ended
  deriving Inhabited

structure Thr where
  cta : Nat
  tid : Nat
  env : Env Reg Loc
  pc : Nat
  regs : Array (Option Nat)
  meets : Nat := 0
  clu : Nat := 0
  pend : Pend := {}
  status : Status := .runs
  lines : Nat := 0

instance : Inhabited Thr :=
  ⟨{ cta := 0, tid := 0, pc := 0, regs := #[], env := {
      code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 0, cluSize := 0, leader := fun _ => 0, policy := fun _ => false,
      bar := fun _ => default, round := fun _ => default, meet := fun _ _ => default } }⟩

/-- A line at which the walk found something wrong, by the thread that came to it first, and how many came. -/
structure Bad where
  pc : Nat
  cta : Nat
  tid : Nat
  why : String
  times : Nat := 1

/-- The walk's state. -/
structure World where
  code : Array (Guard Reg × Instr Reg)
  init : Loc → Val
  space : Loc → Space
  mem : IO.Ref (Std.HashMap Loc Val)
  offers : IO.Ref (Std.HashMap Loc (Array (Option Offer) × Nat × Nat))
  threads : IO.Ref (Array Thr)
  /-- Writes made, so that polling threads that change nothing are seen. -/
  writes : IO.Ref Nat
  /-- Per line: 0 never come to, 1 passed with a false guard only, 2 executed. -/
  seen : IO.Ref (Array Nat)
  /-- Per line: the nanoseconds spent on it. -/
  spent : IO.Ref (Array Nat)
  bad : IO.Ref (Array Bad)
  notes : IO.Ref (Array Bad)
  /-- The responses that `try_cancel` gets, in turn; afterwards it gets a failure. -/
  responses : IO.Ref (List Nat)

variable (w : World)

def World.at (l : Loc) : IO Val := do pure (((← w.mem.get).get? l).getD (w.init l))

/-- What a read of `fp` returns (`Exec.Returns`), 0 for leftover contents, and whether it met any. -/
def World.read (fp : List Loc) : IO (Val × Bool) := do
  match fp with
  | [] => pure (.num 0, false)
  | l :: _ =>
    let mem ← w.mem.get
    let vs := fp.map fun l => (mem.get? l).getD (w.init l)
    match vs.find? Val.obj with
    | some v => pure (v, false)
    | none =>
      let b := (w.space l).bits
      let xs := (vs.map fun | .num n => n | _ => 0).toArray
      pure (.num (join b xs 0 xs.size), vs.any (· == .leftover))

/-- Writes a value at `fp`: an object's state or leftover contents at each location, a number by its slices. -/
def World.write (fp : List Loc) (v : Val) : IO Unit := do
  w.writes.modify (· + 1)
  match v, fp with
  | .num n, l :: _ =>
    let xs := split (w.space l).bits n fp.length #[]
    w.mem.modify fun m => (fp.zip xs.toList).foldl (fun m (l, x) => m.insert l (.num x)) m
  | v, fp => w.mem.modify fun m => fp.foldl (·.insert · v) m

def note (r : IO.Ref (Array Bad)) (t : Thr) (why : String) : IO Unit :=
  r.modify fun bs => match bs.findIdx? (·.pc == t.pc) with
    | some i => bs.modify i fun b => { b with times := b.times + 1 }
    | none => bs.push ⟨t.pc, t.cta, t.tid, why, 1⟩

/-! ## A line's record -/

/-- An event of a record: a thread's, or an access of unit `u` with its unit's accesses, which a copy's source is one of. -/
inductive Item
  | own (e : Ev Loc)
  | unit (as : List (Access Loc Nat .unit)) (a : Access Loc Nat .unit)

instance : Inhabited Item := ⟨.own .exit⟩

def items (r : StepOut Loc) : Array Item :=
  ((r.own.flatMap fun es => es.map Item.own) ++ r.unit.flatMap fun as => as.map (Item.unit as)).toArray

/-- An access's footprint, the value it read, whether it writes, and what it waits for. -/
def Item.facts : Item → List Loc × Option Val × Bool × Option Cond
  | .own (.acc a) => (a.fp, a.op.rv?, a.op.writes, waits a.op)
  | .unit _ a => (a.fp, a.op.rv?, a.op.writes, none)
  | _ => ([], none, false, none)
where
  waits : Op Empty .thread → Option Cond
    | .read _ (.wait c) _ | .rmw _ _ (some (.wait c)) _ => some c
    | _ => none

/-- What a value the line has not been told is called: an arrival count that no word holds. -/
def mark (n : Nat) : Val := .arrived (2 ^ 64 + n)

def marked : Val → Option Nat
  | .arrived n => if 2 ^ 64 ≤ n then some (n - 2 ^ 64) else none
  | _ => none

/-- The value of an access that writes (`Exec.wv`), and why the access is undefined (`Exec.Invalid`), if it is. `old` is whether an object lies there. -/
def effect {R : Type} [Repr R] {p : Perf} (src : R → Val) (old : Bool) (op : Op R p) : Option Val × Option String :=
  let undefined := if op.defined then none else some s!"undefined on what it read: {repr op}"
  match op with
  | .write _ n => (some (.num n), if old then some "a store over an object (S:28747-28750)" else none)
  | .fresh c => (some (.mbar (MbState.fresh c.1)), if old then some "mbarrier.init over an object" else none)
  | .copy s => (some (src s), if old then some "a copy over an object (S:28747-28750)" else none)
  | .rmw _ u _ v => (some ((u.eval v).getD v), undefined)
  | _ => (none, undefined)

/-- Does one event. -/
def World.commit (t : Thr) (it : Item) : IO Unit := do
  let go {R : Type} [Repr R] {p : Perf} (fp : List Loc) (src : R → Val) (op : Op R p) : IO Unit := do
    let old ← match fp, op.writes && !op.reads with
      | l :: _, true => (·.obj) <$> w.at l
      | _, _ => pure false
    let (v, why) := effect src old op
    if let some v := v then w.write fp v
    if let some why := why then note w.bad t why
  match it with
  | .own (.acc a) => go a.fp (fun e : Empty => nomatch e) a.op
  | .unit as a => go a.fp (fun s => ((as[s]?).bind (·.op.rv?)).getD (.num 0)) a.op
  | _ => pure ()

/-! ## A line -/

/-- The picks tried for a line, the likely one first, then the search's (`choices`). -/
def picks (env : Env Reg Loc) (s : TState Reg) (p : Pend) (i : Instr Reg) : List Pick :=
  let num n : Pick := { num := fun _ => n, approx := fun _ _ _ => none }
  let more := fun (_ : Unit) => (choices env s (fun _ => 0) p.known p.ins false [0, 1] i).1.map (·.2)
  match i with
  | .alu o _ xs => num (o.apply (xs.map (s.num env))) :: more ()
  | .tryCancel .. => [num (p.response.getD 0)]
  | .approx .. | .spin .. | .casSpin .. | .tmapReplace .. | .activemask _ => more ()
  | _ => [num 0]

/-- The line's step on what it has been told so far, marks for the rest: the first pick that gives one. -/
def attempt (env : Env Reg Loc) (s : TState Reg) (p : Pend) (g : Guard Reg) (i : Instr Reg) : Option (StepOut Loc × TState Reg) :=
  let told : Told := {
    own := fun j => (p.known.get? (2 * j)).getD (mark (2 * j))
    unit := fun u j => let n := 2 * Nat.pair u j + 1; (p.known.get? n).getD (mark n)
    ins := p.ins.getD fun _ => none }
  let first := (picks env s p i).findSome? fun k => step env s told k g i
  first.orElse fun _ => (choices env s (fun _ => 0) p.known p.ins false [0, 1] i).1.findSome? fun c => step env s told c.2 g i

/-- What stops a `tcgen05.mma` (`Instr.step`'s arm), the first of its conditions that does not hold. -/
def whyMma (env : Env Reg Loc) (s : TState Reg) : Instr Reg → String
  | .mma k d o a aT b i ms sc en =>
    match env.mmaOf s k d o a aT b i ms sc en, env.sides with
    | none, _ => "its instruction descriptor is not one the model reads (IDesc.of, D229); "
    | _, none => "its CTA has no rank; "
    | some x, some ss =>
      if !x.ok ss.length then "its form is not one the model reads (Mma.ok); "
      else if (x.arith env.arch).isNone then s!"no measured arithmetic for its element types on sm_{env.arch} (Numerics.paths, D15); "
      else "a descriptor or a cell it names is none; "
  | _ => ""

/-- Why a line has no step: the registers it reads that were never written, or its operands' values and what each names. -/
def whyStuck (env : Env Reg Loc) (s : TState Reg) (g : Guard Reg) (i : Instr Reg) : String :=
  let srcs := Guard.srcs g ++ i.srcs
  let unset := srcs.filterMap fun x => if (s.val env x).isNone then x.reg? else none
  if !unset.isEmpty then s!"no step: it reads {unset.length} register(s) never written (D82), operand {(srcs.findIdx fun x => (s.val env x).isNone)}"
  else
    let names := fun (n : Nat) => ([("generic", Win.generic), ("shared", .sp .shared), ("cluster", .cluster)].filterMap fun (x, sp) =>
      (env.locate sp 1 n).map fun l => s!"{x} {(repr l).pretty 200}")
    let vals := srcs.map fun x => let v := s.num env x
      s!"0x{String.ofList (Nat.toDigits 16 v)}" ++ (match names v with | [] => "" | ns => s!" ({"; ".intercalate ns})")
    s!"no step{if Cert.stuckAt { env with code := [(g, i)] } { s with pc := 0 } then " whatever it is told or picks" else " found"}; {whyMma env s i}operands {", ".intercalate vals}; {(repr i).pretty 400}"

inductive Went | on | blocked | stopped

/-- One line of a thread, or as much of it as can be done now. -/
partial def World.line (t : Thr) (past : Nat) : IO (Thr × Went) := do
  let some (g, i) := w.code[t.pc]? | pure ({ t with status := .ended }, .stopped)
  let env := t.env
  let s : TState Reg := { pc := t.pc, regs := fun r => (t.regs[r]?).join, meets := t.meets, clu := t.clu }
  -- past a line that fails (`Fails.error`), 0 in each register it writes
  let fail := fun (t : Thr) (why : String) => do
    note w.bad t why
    if past < (← w.bad.get).size then return (t, Went.stopped)
    let s' := s.past env i { num := fun _ => 0, approx := fun _ _ _ => none }
    let regs := i.dsts.foldl (fun rs d => rs.set! d (some 0)) t.regs
    pure ({ t with pc := s'.pc, regs, pend := {}, status := .runs, lines := t.lines + 1 }, Went.on)
  let on := g.eval env s
  w.seen.modify fun a => a.modify t.pc fun x => max x (if on == some true then 2 else 1)
  -- past a register never written, the line does what it does with a number there (`Fails.unset`), here 0
  let unset := ((Guard.srcs g ++ if on == some false then [] else i.srcs).filter fun x => (s.val env x).isNone).filterMap Src.reg?
  if !unset.isEmpty then
    note w.bad t (whyStuck env s g i)
    if past < (← w.bad.get).size then return (t, .stopped)
    return ({ t with regs := unset.foldl (·.set! · (some 0)) t.regs }, .on)
  let mut p := t.pend
  if on == some true then
    if i matches .tryCancel .. then if p.response.isNone then
      let r ← w.responses.modifyGet fun | [] => (0, []) | r :: rs => (r, rs)
      p := { p with response := some r }
    -- a meeting: offer, and wait for the instance to fill
    if i.mask.isSome && p.ins.isNone then
      if p.meet.isNone then
        let some (r, _) := attempt env s p g i | return ← fail t (whyStuck env s g i)
        let some (l, o) := r.own.flatten.findSome? fun | .meet l o _ => some (l, o) | _ => none
          | return ← fail t "a meeting that offers nothing"
        let n := env.peers (((i.mask.bind (s.val env)).getD full) % 2 ^ 32)
        w.offers.modify fun m =>
          let (os, k, x) := (m.get? l).getD (Array.replicate 32 none, 0, 0)
          m.insert l (os.set! env.lane.val (some o), k + 1, x)
        p := { p with meet := some (l, n) }
      if let some (l, n) := p.meet then
        let (os, k, _) := ((← w.offers.get).get? l).getD (#[], 0, 0)
        if k < n then return ({ t with pend := p, status := .meets l n }, .blocked)
        p := { p with ins := some fun q => (os[q.val]?).join }
  let mut out := attempt env s p g i
  repeat
    let some (r, s') := out | return ← fail { t with pend := p } (whyStuck env s g i)
    let its := items r
    -- tell the reads up to the first event that writes or waits
    let mut k := p.done
    let mut told := false
    let mut stop := false
    let mut stage := p.done
    while k < its.size && !stop do
      let (fp, v, writes, wait) := its[k]!.facts
      if let some n := v.bind marked then
        let (v, leftover) ← w.read fp
        if leftover then
          let sp := (fp.head?.map w.space).getD .global
          if sp == .local || sp == .tmem then
            if !(writes && sp == .tmem) then note w.bad t s!"reads contents nobody wrote in {repr sp} (Exec.ReadsLeftover)"
          else if !writes then note w.notes t s!"reads {repr sp} contents nobody wrote"
        p := { p with known := p.known.insert n v, last := n }
        told := true
      -- an MMA's units read beside each other
      stop := (writes && !(i matches .mma ..)) || wait.isSome
      k := k + 1
      stage := k
    if told then out := attempt env s p g i; continue
    -- do them
    for j in [p.done:stage] do
      let it := its[j]!
      let (fp, v, _, wait) := it.facts
      if let (some c, some v) := (wait, v) then
        if c.eval v != some true then
          if (c.eval v).isNone then return ← fail { t with pend := p } s!"a wait undefined on what it read: {repr v}"
          return ({ t with pend := { p with known := p.known.erase p.last, done := j }, status := .waits fp c }, .blocked)
      w.commit t it
      p := { p with done := j + 1 }
    if past < (← w.bad.get).size then return ({ t with pend := p }, .stopped)
    if its.size ≤ p.done then
      -- the instance is dropped once every lane has left it
      if let some (l, n) := p.meet then
        w.offers.modify fun m => match m.get? l with
          | some (os, k, x) => if n ≤ x + 1 then m.erase l else m.insert l (os, k, x + 1)
          | none => m
      let failed := r.own.any (·.contains .fail)
      if failed then
        note w.bad t s!"it fails: {(repr i).pretty 400}"
        if past < (← w.bad.get).size then return ({ t with pend := p }, .stopped)
      let vals := if on == some true then i.dsts.map fun d => (d, s'.regs d) else []
      let regs := vals.foldl (fun rs (d, v) => rs.set! d v) t.regs
      return ({ t with pc := s'.pc, regs, meets := s'.meets, clu := s'.clu, pend := {}, status := .runs, lines := t.lines + 1 }, .on)
  unreachable!

/-! ## The schedule -/

def World.wakes (t : Thr) : IO Bool := match t.status with
  | .runs => pure true
  | .ended => pure false
  | .meets l n => do pure (n ≤ (((← w.offers.get).get? l).getD (#[], 0, 0)).2.1)
  | .waits fp c => do pure (c.eval (← w.read fp).1 != some false)

/-- How a walk ended. -/
inductive End
  | done | wrong | stuck | polls | time
  deriving BEq

/-- Runs the threads in turn, each until it waits or has done `quantum` lines, until all have ended (`.wrong` where something was wrong on the way or is held at the end), something is wrong at more than `past` lines, none can go on, or `ms` milliseconds have passed. -/
partial def World.walk (past ms : Nat) (quantum : Nat := 4096) : IO End := do
  let start ← IO.monoMsNow
  let mut idle := 0
  repeat
    let n := (← w.threads.get).size
    let writes ← w.writes.get
    let mut went := false
    let mut left := false
    for j in [0:n] do
      let t ← w.threads.modifyGet fun ts => (ts[j]!, ts)
      if t.status matches .ended then continue
      left := true
      if !(← w.wakes t) then continue
      let mut t := t
      for _ in [0:quantum] do
        let (before, pc, from_) := (t.pend.done, t.pc, ← IO.monoNanosNow)
        let (t', how) ← w.line t past
        let ns := (← IO.monoNanosNow) - from_
        w.spent.modify (·.modify pc (· + ns))
        t := t'
        match how with
        | .on => went := true
        | .blocked => if before < t.pend.done || !(t.pend.meet.isNone) then went := true
                      break
        | .stopped => break
      w.threads.modify (·.set! j t)
      if past < (← w.bad.get).size then return .wrong
      if ms ≤ (← IO.monoMsNow) - start then return .time
    if !left then
      -- an object held at the end (`Exec.Leak`)
      for (l, v) in ← w.mem.get do if v.owed then
        w.bad.modify (·.push ⟨w.code.size - 1, l.home, 0, s!"held at the end: {(repr l).pretty 200}, {(repr v).pretty 200}", 1⟩)
      return if (← w.bad.get).isEmpty then .done else .wrong
    if !went then return .stuck
    idle := if writes == (← w.writes.get) then idle + 1 else 0
    if 64 < idle then return .polls
  unreachable!

/-- The first CTA of the launch's `n`-th cluster, `x` fastest. -/
def cluster (K : Clusters) (n : Nat) : Nat :=
  let (i, j, k) := pos (K.grid.1 / K.shape.1, K.grid.2.1 / K.shape.2.1, K.grid.2.2 / K.shape.2.2) n
  linearIndex K.grid (i * K.shape.1, j * K.shape.2.1, k * K.shape.2.2)

/-- The response that names the `n`-th cluster (`clcAnswer`). -/
def grant (K : Clusters) (n : Nat) : Nat :=
  let (x, y, z) := pos K.grid (cluster K n)
  2 ^ clcSuccess + x * 2 ^ (clcField .x).1 + y * 2 ^ (clcField .y).1 + z * 2 ^ (clcField .z).1

/-- The world before a launch's clusters `run` start; `grants` other clusters are handed to the first requests. -/
def World.start (ℓ : KLaunch) (d : KDecoded) (run : List Nat) (grants : Nat) : IO World := do
  let K := ℓ.clusters
  let nregs := (codeRegs d.body).foldl max 0 + d.sregs.length + 1
  let threads := (run.flatMap fun n => (List.range (PTX.vol ℓ.cluster)).flatMap fun r =>
    let c := K.cta (cluster K n) r
    (List.range ℓ.nthreads).map fun t =>
      let env := ℓ.env d c t
      ({ cta := c, tid := t, env, pc := env.entry, regs := ((List.range nregs).map env.initial).toArray } : Thr)).toArray
  let others := (List.range (ℓ.nctas / PTX.vol ℓ.cluster)).filter (!run.contains ·) |>.take grants
  pure { code := d.body.toArray, init := ℓ.init d, space := d.V.spaceOf, mem := ← IO.mkRef {}, offers := ← IO.mkRef {}, threads := ← IO.mkRef threads,
         writes := ← IO.mkRef 0, seen := ← IO.mkRef (Array.replicate d.body.length 0), spent := ← IO.mkRef (Array.replicate d.body.length 0), bad := ← IO.mkRef #[], notes := ← IO.mkRef #[],
         responses := ← IO.mkRef (others.map (grant K)) }

/-! ## The report -/

/-- The text with its comments blanked, its lines kept. -/
partial def uncomment : List Char → List Char
  | '/' :: '/' :: cs => uncomment (cs.dropWhile (· != '\n'))
  | '/' :: '*' :: cs => skip cs
  | '"' :: cs => '"' :: quoted cs
  | c :: cs => c :: uncomment cs
  | [] => []
where
  skip : List Char → List Char
    | '*' :: '/' :: cs => uncomment cs
    | '\n' :: cs => '\n' :: skip cs
    | _ :: cs => skip cs
    | [] => []
  quoted : List Char → List Char
    | '"' :: cs => '"' :: uncomment cs
    | c :: cs => (if c == ';' || c == '{' || c == '}' then ' ' else c) :: quoted cs
    | [] => []

/-- The statements of a text's one entry, in order, each with its line. -/
def statements (text : String) : Array (Nat × String) := Id.run do
  let mut out := #[]
  let mut line := 1
  let mut start := 1
  let mut cur := ""
  let mut body := false
  let mut vec := false      -- in an operand's braces
  for c in uncomment text.toList do
    let bare := cur.trimAscii.toString
    if bare.isEmpty then start := line
    if !body then
      if c == ';' then cur := ""
      else if c == '{' then
        body := (cur.splitOn ".entry").length > 1
        cur := ""
      else cur := cur.push c
    else if c == '\n' && (bare.startsWith ".loc" || bare.startsWith ".file") then cur := ""
    else if c == ';' then
      if !bare.isEmpty && !bare.startsWith "." && (bare.splitOn ".branchtargets").length == 1 then out := out.push (start, bare)
      cur := ""
    else if c == '{' && bare.isEmpty then cur := ""
    else if c == '}' && !vec then cur := ""
    else if c == '\n' && bare.endsWith ":" && !bare.endsWith "::" then cur := ""     -- a label
    else
      if c == '{' then vec := true
      if c == '}' then vec := false
      cur := cur.push (if c == '\n' || c == '\t' then ' ' else c)
    if c == '\n' then line := line + 1
  out

/-- Each line of the decoded code with its statement's number: `bodyLines`' count, read again. -/
def places (text : String) (name : Option String) : Except String (Array Nat) := do
  let some (.word _ :: .word _ :: .word _ :: ts) := lex text | throw "lex"
  let (_, ts) ← targetOf ts
  let tops ← topsOf ts
  let d ← decodeKernelText text name
  let some (ps, body) := tops.findSome? (fun
    | .entry nm ps _ body => if name.all (· == nm) then some (ps, body) else none
    | _ => none) | throw "no entry"
  let decls := tops.filterMap fun | .decl d => some d | _ => none
  let ((mods, ps, body), _) := (do pure (← (decls.filter (·.space != "const")).mapM apart, ← ps.mapM apart, ← apartIn body) : StateM (List String) _).run []
  let (sreg, initial) := launchedSlots (launchedUsedOf body)
  let ((b, _), _) ← (readBody { name := fun _ => none, sreg } d.V [[], ps.flatMap (varFrame d.V), mods.flatMap (varFrame d.V)] initial.regs.length body).run initial
  pure (← bodyLines b.code b.labels).2

/-- Prints what a walk found. -/
def World.report (text : String) (name : Option String) (how : End) (ms : Nat) : IO Unit := do
  let stmts := statements text
  let pos := (places text name).toOption.getD #[]
  -- the statement a code line comes from: the last that starts at or before it
  let stmtOf := fun pc => (pos.zipIdx.foldl (fun (a : Option Nat) (p, k) => if p ≤ pc && (match a with | some a => pos[a]! < p | none => true) then some k else a) none).getD 0
  let show_ := fun pc => if pos.size != stmts.size then s!"code line {pc} ({pos.size} statements read, {stmts.size} seen)"
    else let (l, s) := stmts[stmtOf pc]?.getD (0, "exit"); s!"line {l}: {s}"
  let threads ← w.threads.get
  let ended := (threads.filter (·.status matches .ended)).size
  IO.println s!"{match how with | .done => "DONE" | .wrong => "WRONG" | .stuck => "STUCK" | .polls => "POLLS" | .time => "TIME"}: {ended} of {threads.size} threads ended, {(threads.map (·.lines)).foldl (· + ·) 0} lines executed, {ms} ms"
  for b in ← w.bad.get do
    IO.println s!"BAD {show_ b.pc}\n    CTA {b.cta} thread {b.tid}{if b.times == 1 then "" else s!" and {b.times - 1} more"}: {b.why}"
  for b in ← w.notes.get do
    IO.println s!"note {show_ b.pc}: {b.why} (CTA {b.cta} thread {b.tid})"
  if how != .done then
    let mut groups : Array (Nat × String × Nat × Nat × Nat) := #[]
    for t in threads do
      let what := match t.status with
        | .meets _ n => s!"waits for its warp ({n} lanes)" | .waits fp c => s!"waits at {(repr fp.head?).pretty 200} for {(repr c).pretty 200}" | .ended => "" | .runs => "runs"
      if what != "" then
        groups := match groups.findIdx? fun g => g.1 == t.pc && (g.2.1 == what || (t.status matches .waits ..)) with
          | some i => groups.modify i (fun (a, b, c, d, n) => (a, b, c, d, n + 1))
          | none => groups.push (t.pc, what, t.cta, t.tid, 1)
    for (pc, what, c, t, n) in groups do
      IO.println s!"at {show_ pc}\n    {n} threads, such as CTA {c} thread {t}: {what}"
  let spent := (← w.spent.get).zipIdx.qsort (fun a b => a.1 > b.1)
  IO.println s!"slowest: {"; ".intercalate ((spent.toList.take 3).map fun (ns, pc) => s!"{ns / 1000000} ms {(show_ pc).take 60}")}"
  if pos.size == stmts.size then
    let seen ← w.seen.get
    let ranges := fun (want : Nat → Bool) => Id.run do
      let mut rs : Array (Nat × Nat × Nat) := #[]
      for k in [0:stmts.size] do
        let a := pos[k]!
        if a != pos[k + 1]?.getD (seen.size - 1) && want (seen[a]?.getD 0) then
          let l := stmts[k]!.1
          rs := match rs.back? with
            | some (x, _, k') => if k' + 1 == k then rs.pop.push (x, l, k) else rs.push (l, l, k)
            | none => rs.push (l, l, k)
      rs
    let count := fun (want : Nat → Bool) => ((List.range stmts.size).filter fun k => pos[k]! != pos[k + 1]?.getD (seen.size - 1) && want (seen[pos[k]!]?.getD 0)).length
    let pr := fun (rs : Array (Nat × Nat × Nat)) => ", ".intercalate (rs.toList.map fun (a, b, _) => if a == b then s!"{a}" else s!"{a}-{b}")
    IO.println s!"{count fun _ => true} statements: {count (· == 2)} executed, {count (· == 1)} passed under a false guard only, {count (· == 0)} never reached"
    IO.println s!"false guard only, lines: {pr (ranges (· == 1))}"
    IO.println s!"never reached, lines: {pr (ranges (· == 0))}"

/-- Walks the clusters `run` of a launch of `text` and prints what it found; whether every thread came to its end with nothing wrong. -/
def walk (text : String) (ℓ : KLaunch) (name : Option String := none) (run : List Nat := [0]) (grants : Nat := 1) (past : Nat := 0)
    (seconds : Nat := 600) : IO Bool := do
  match decodeKernelText text name with
  | .error e => IO.println s!"UNREAD: {e}"; pure false
  | .ok d =>
    let start ← IO.monoMsNow
    let w ← World.start ℓ d run grants
    let how ← w.walk past (1000 * seconds)
    w.report text name how ((← IO.monoMsNow) - start)
    pure (how == .done && (← w.bad.get).isEmpty)

end Lachesis.Walk
