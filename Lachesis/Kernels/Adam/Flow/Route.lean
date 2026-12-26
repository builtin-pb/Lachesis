import Kernels.Adam.Flow.Rewrite

/-!
# Computing a Flow walk inside Lean's kernel

The Kit's bank is a hash map. Its bucket index uses the platform word size, which does not reduce in the kernel. Here the registers are lists of writes, newest first. Each step commutes with building the Kit's bank from that list. The resulting path is a path of the Kit's own walk.
-/

namespace Lachesis.Flow

structure Route where
  log : Log
  next : Nat
  regs : Bindings

def Route.path (p : Route) : Path := ⟨p.log, p.next, bank p.regs⟩

namespace Route

private def readReg (reduce : Term → Term) (window : Nat) (b : Bindings) : Src Nat → Option Value
  | .reg d => b.lookup d
  | .imm n => some (some (.lit n))
  | .shared n => some (some (.lit (window + n)))
  | .disp d w k => (b.lookup d).map (fun v => disp reduce v w k)

private theorem read_bank (f : Term → Term) (w : Nat) (b : Bindings) :
    read f w (bank b) = readReg f w b := by
  funext a
  cases a <;> simp [read, readReg, bank_get]

private def test (cfg : Config) (b : Bindings) (pc : Nat) : Guard Nat → Option Bool
  | none => some true
  | some (d, pos) => do
    let v ← b.lookup d
    match v with
    | some (.lit n) => return (n != 0) == pos
    | _ => cfg.choose pc

private theorem test_eq (cfg : Config) (b : Bindings) (pc : Nat) (g : Guard Nat) :
    enabled cfg (bank b) pc g = test cfg b pc g := by
  rcases g with _ | ⟨d,pos⟩
  · rfl
  simp only [enabled, branch, test, bank_get]
  cases b.lookup d with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some t => cases t <;> rfl

private def put (b : Bindings) (ds : List Nat) (vs : List Value) : Bindings :=
  (ds.zip vs).foldl (fun t p => p :: t) b

theorem fold_bank {α β : Type} (f : β → Nat × α) (xs : List β) (b : List (Nat × α)) :
    xs.foldl (fun t x => Std.HashMap.insert t (f x).1 (f x).2) (bank b) =
      bank (xs.foldl (fun t x => f x :: t) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih (f x :: b)

private theorem write_bank (b : Bindings) (ds : List Nat) (vs : List Value) :
    write (bank b) ds vs = bank (put b ds vs) :=
  fold_bank id (ds.zip vs) b

private def evalSilent (f : Term → Term) (w pc : Nat) (b : Bindings) : Instr Nat → Option (Nat × Bindings)
  | .alu o d srcs => do
    guard (srcs.length = o.arity ∧ o.standard)
    let xs ← srcs.mapM (readReg f w b)
    return (pc+1, (d,compute f o xs) :: b)
  | .approx g _ d srcs => do
    guard (srcs.length = g.arity)
    let _ ← srcs.mapM (readReg f w b)
    return (pc+1, (d,none) :: b)
  | .unpack w' ds a => do
    let v ← readReg f w b a
    return (pc+1, ds.zipIdx.foldl (fun t (d,i) => (d,part f v (i*w') w') :: t) b)
  | .bra t => some (t,b)
  | _ => none

private theorem calc_eq (f : Term → Term) (w pc : Nat) (b : Bindings) (i : Instr Nat) :
    silent f w pc (bank b) i = (evalSilent f w pc b i).map (fun (n,r) => (n, bank r)) := by
  cases i <;> try rfl
  case alu o d srcs =>
    simp only [silent, evalSilent, read_bank]
    cases guard (f := Option) (srcs.length = o.arity ∧ o.standard) <;>
      cases srcs.mapM (readReg f w b) <;> rfl
  case approx g _ d srcs =>
    simp only [silent, evalSilent, read_bank]
    cases guard (f := Option) (srcs.length = g.arity) <;>
      cases srcs.mapM (readReg f w b) <;> rfl
  case unpack w' ds a =>
    simp only [silent, evalSilent, read_bank]
    cases readReg f w b a with
    | none => rfl
    | some v =>
      exact congrArg (fun t => some (pc+1,t))
        (fold_bank (fun (z : Nat × Nat) => (z.1,part f v (z.2*w') w')) ds.zipIdx b)

private structure Step where
  next : Nat
  regs : Bindings
  call : Option Call := none

private def step (cfg : Config) (n pc : Nat) (b : Bindings) (line : Line) (cursor : Nat) : Option Step := do
  if !(← test cfg b pc line.1) then return ⟨pc+1, b, none⟩
  if let some (q,b') := evalSilent cfg.reduce cfg.window pc b line.2 then
    return ⟨q,b',none⟩
  let p ← port line.2
  let vs ← p.inputs.mapM (readReg cfg.reduce cfg.window b)
  let _ ← p.data.mapM (readReg cfg.reduce cfg.window b)
  let ts ← vs.mapM id
  let c : Call := ⟨p.tag,ts⟩
  let out ← cfg.reply pc cursor c
  return ⟨nextPC n pc p.tag, put b p.outputs out, some c⟩

private theorem step_ok {cfg : Config} {n pc cursor : Nat} {b : Bindings} {line : Line} {z : Step}
    (h : step cfg n pc b line cursor = some z) :
    move cfg n pc (bank b) line cursor = some ⟨z.next,bank z.regs,z.call⟩ := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,h⟩ := h
  simp only [move, test_eq, ha, Option.bind_eq_bind, Option.bind_some, calc_eq]
  cases a
  · cases h; rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases he : evalSilent cfg.reduce cfg.window pc b line.2 with
  | some r =>
    rw [he] at h
    cases h
    rfl
  | none =>
    rw [he] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p,hp,vs,hv,_,hd,ts,ht,out,ho,h⟩ := h
    cases h
    simp only [hp,request,read_bank,hv,hd,ht,ho,Option.map_none,Option.bind_some,
      Option.bind_eq_bind,write_bank]
    rfl

def run (cfg : Config) (code : Array Line) (stop : Nat) : Nat → Nat → Bindings → (cursor : Nat := 0) → Option Route
  | 0, _, _, _ => none
  | fuel+1, pc, b, cursor => do
    let m ← step cfg code.size pc b (← code[pc]?) cursor
    if pc < m.next ∧ m.next < stop then
      let r ← run cfg code stop fuel m.next m.regs (cursor + m.call.isSome.toNat)
      return { r with log := (pc,m.call) :: r.log }
    else return ⟨[(pc,m.call)],m.next,m.regs⟩

theorem walk_of_run {cfg : Config} {code : Array Line} {stop fuel pc cursor : Nat} {b : Bindings} {p : Route}
    (h : run cfg code stop fuel pc b cursor = some p) :
    walk cfg code stop fuel pc (bank b) cursor = some p.path := by
  induction fuel generalizing pc b cursor p with
  | zero => contradiction
  | succ fuel ih =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨line,hl,m,hm,h⟩ := h
    rw [walk,hl]
    simp only [Option.bind_eq_bind,Option.bind_some,step_ok hm]
    split at h
    · rename_i hlt
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨q,hq,h⟩ := h
      cases h
      rw [ite_eq_left hlt,ih hq]
      rfl
    · rename_i hlt
      cases h
      rw [ite_eq_right hlt]
      rfl

end Route
end Lachesis.Flow
