import Tools.Decode.Names
import Lean.Elab.ElabRules
/-! # A body read item by item -/
namespace Lachesis.Shape
open Front

/-- `readBody`'s loop state. -/
abbrev Loop := List Frame × List Nat × Nat × Nat × Array (Stm × List Nat) × List (String × Nat × Nat) × List (String × List Nat × List String)

open Lean Meta in
private def part (loop : Bool) : Elab.Term.TermElabM Expr := do
  let some v := (← getConstInfo ``readBody).value? | throwError "readBody has no value"
  lambdaTelescope v fun xs r => do
    let some call := (← zetaReduce r).find? (·.isAppOfArity ``Bind.bind 6) | throwError "readBody has no loop"
    let some it := (call.getAppArgs[4]!).find? (·.isAppOf ``ForIn.forIn) | throwError "readBody has no loop"
    -- `E0 V frames0 n items nb0`
    if loop then mkLambdaFVars #[xs[0]!, xs[1]!] it.appArg! else return call.appArg!

/-- One item's step in `readBody`. -/
def step : Names → Vars → BItem → Loop → DM (ForInStep Loop) := by_elab part true

/-- What `readBody` makes of its loop's end. -/
def close : Loop → DM (Body × Nat × Nat × Frame) := by_elab part false

theorem readBody_eq (E0 : Names) (V : Vars) (fs : List Frame) (n : Nat) (items : List BItem) (nb : Nat) :
    readBody E0 V fs n items nb = (forIn items ((fs, [0], nb, n, #[], [], []) : Loop) (step E0 V)) >>= close := by
  rw [readBody.eq_def]; rfl

/-- Where a reading stands: the frames and blocks around it, the next block's, declared register's and statement's
number, the registers numbered and the warnings. -/
structure At where
  fs : List Frame
  bs : List Nat
  nb : Nat
  next : Nat
  pc : Nat
  rs : List (Option Nat)
  w : Warned

/-- What a stretch of items gives. -/
structure Got where
  code : List (Stm × List Nat) := []
  labels : List (String × Nat × Nat) := []
  tables : List (String × List Nat × List String) := []

def Got.append (a b : Got) : Got :=
  ⟨a.code ++ b.code, a.labels ++ b.labels, a.tables ++ b.tables⟩

/-- The loop's state at `s` after `g`. -/
def At.loop (s : At) (g : Got) : Loop := (s.fs, s.bs, s.nb, s.next, g.code.toArray, g.labels, g.tables)

variable {E : Names} {V : Vars}

/-- The items `xs`, read from `s`, give `g` and lead to `t`, whatever was read before them and comes after. -/
def Runs (E : Names) (V : Vars) (s : At) (xs : List BItem) (g : Got) (t : At) : Prop :=
  ∀ g₀ : Got, g₀.code.length = s.pc → t.pc = s.pc + g.code.length ∧ ∀ tail,
    (forIn (xs ++ tail) (s.loop g₀) (step E V)) ⟨s.rs, s.w⟩ = (forIn tail (t.loop (g₀.append g)) (step E V)) ⟨t.rs, t.w⟩

theorem Runs.append {s t u xs ys g h} (a : Runs E V s xs g t) (b : Runs E V t ys h u) : Runs E V s (xs ++ ys) (g.append h) u := by
  intro g₀ e
  obtain ⟨e₁, a⟩ := a g₀ e
  obtain ⟨e₂, b⟩ := b (g₀.append g) (by simp [Got.append, e, e₁])
  refine ⟨by simp [Got.append, e₁, e₂, Nat.add_assoc], fun tail => ?_⟩
  rw [List.append_assoc, a, b]
  simp [Got.append, List.append_assoc]

theorem Runs.nil {s} : Runs E V s [] {} s := fun g₀ _ => ⟨rfl, fun tail => by simp [Got.append]⟩

/-- One item, by its step. -/
theorem Runs.one {s t x g} (pc : t.pc = s.pc + g.code.length)
    (h : ∀ g₀, g₀.code.length = s.pc → step E V x (s.loop g₀) ⟨s.rs, s.w⟩ = .ok (.yield (t.loop (g₀.append g)), ⟨t.rs, t.w⟩)) : Runs E V s [x] g t := by
  intro g₀ e
  refine ⟨pc, fun tail => ?_⟩
  rw [List.singleton_append, List.forIn_cons]
  show (step E V x (s.loop g₀) ⟨s.rs, s.w⟩).bind _ = _
  rw [h g₀ e]; rfl

theorem Runs.open {s : At} : Runs E V s [.open] {} { s with fs := [] :: s.fs, bs := s.nb :: s.bs, nb := s.nb + 1 } :=
  .one rfl fun g₀ _ => by simp [Got.append]; rfl

theorem Runs.close {s : At} : Runs E V s [.close] {} { s with fs := s.fs.drop 1, bs := s.bs.drop 1 } :=
  .one rfl fun g₀ _ => by simp only [Got.append, List.append_nil]; rfl

theorem Runs.label {s : At} {l} : Runs E V s [.label l] { labels := [(l, s.bs.headD 0, s.pc)] } s :=
  .one rfl fun g₀ e => by simp only [Got.append, List.append_nil, ← e]; rfl

theorem Runs.targets {s : At} {l ls} : Runs E V s [.targets l ls] { tables := [(l, s.bs, ls)] } s :=
  .one rfl fun g₀ _ => by simp only [Got.append, List.append_nil]; rfl

/-- The names a declaration joins to the innermost frame. -/
def Joined (fr : Frame) : List Frame → List Frame := fun fs => (fr ++ fs.headD []) :: fs.drop 1

theorem Runs.reg {s : At} {d fr} (hs : d.space = "reg") (h : regNamesOf d s.next = .ok fr)
    (o : (Frame.once (fr ++ s.fs.headD []) : DM Unit) = pure ()) :
    Runs E V s [.decl d] {} { s with fs := Joined fr s.fs, next := s.next + fr.length } := by
  refine .one rfl fun g₀ _ => ?_
  simp only [step, hs, beq_self_eq_true, ite_true, h, At.loop, Got.append, List.append_nil]
  show ((Frame.once (fr ++ s.fs.headD []) : DM Unit) ⟨s.rs, s.w⟩).bind _ = _
  rw [o]; rfl

theorem Runs.var {s : At} {d} (hs : d.space ≠ "reg") (hp : d.space ≠ "param")
    (o : (Frame.once (varFrame V d ++ s.fs.headD []) : DM Unit) = pure ()) :
    Runs E V s [.decl d] {} { s with fs := Joined (varFrame V d) s.fs } := by
  refine .one rfl fun g₀ _ => ?_
  simp only [step, beq_iff_eq, hs, hp, ite_false, At.loop, Got.append, List.append_nil]
  show ((Frame.once (varFrame V d ++ s.fs.headD []) : DM Unit) ⟨s.rs, s.w⟩).bind _ = _
  rw [o]; rfl

theorem Runs.param {s : At} {d fr rs'} (hp : d.space = "param") (h : frameVars d ⟨s.rs, s.w⟩ = .ok (fr, ⟨rs', s.w⟩))
    (o : (Frame.once (fr ++ s.fs.headD []) : DM Unit) = pure ()) :
    Runs E V s [.decl d] {} { s with fs := Joined fr s.fs, rs := rs' } := by
  refine .one rfl fun g₀ _ => ?_
  have e : ¬ ("param" == "reg") = true := by decide
  simp only [step, hp, e, beq_self_eq_true, ite_true, At.loop, Got.append, List.append_nil]
  show ((frameVars d) ⟨s.rs, s.w⟩).bind _ = _
  rw [h]
  show ((Frame.once (fr ++ s.fs.headD []) : DM Unit) ⟨rs', s.w⟩).bind _ = _
  rw [o]; rfl

theorem Runs.stmt {s : At} {st g o r rs' w'} (h : readStmt table { E with name := nameIn s.fs } st ⟨s.rs, s.w⟩ = .ok ((g, o, r), ⟨rs', w'⟩)) :
    Runs E V s [.stmt st] { code := [((g, o), s.bs)] } { s with pc := s.pc + 1, rs := rs', w := w' } := by
  refine .one rfl fun g₀ _ => ?_
  simp only [step, At.loop, Got.append, List.append_nil]
  show ((readStmt table { E with name := nameIn s.fs } st) ⟨s.rs, s.w⟩).bind _ = _
  rw [h]
  simp only [← List.push_toArray]
  rfl

/-! ## The whole body -/

/-- The key of the label `l` named in the blocks `chain` (`readBody`). -/
def keyIn (names : List (String × Nat)) (chain : List Nat) (l : String) : String :=
  s!"{l}@{(chain.find? (fun b => names.contains (l, b))).getD 0}"

/-- A statement's reading, its label's key found. -/
def resolve (names : List (String × Nat)) : Stm × List Nat → Stm := fun ((g, o), chain) => match o with
  | .bra l => (g, .bra (keyIn names chain l))
  | .brx i t => (g, .brx i (keyIn names chain t))
  | o => (g, o)

/-! ## Bodies, their labels' keys found

A stretch's reading (`Runs`) with every branch already at its label's key, among the labels `names` of the whole body. Each rule
puts one item before a stretch. -/

/-- What a stretch gives: its statements' readings, labels and tables. -/
def Goes (names : List (String × Nat)) (E : Names) (V : Vars) (s : At) (xs : List BItem) (code : List Stm) (ls : List (String × Nat × Nat))
    (ts : List (String × List Nat × List String)) (t : At) : Prop :=
  ∃ c, c.map (resolve names) = code ∧ Runs E V s xs ⟨c, ls, ts⟩ t

variable {names : List (String × Nat)} {fs rest : List Frame} {bs : List Nat}
  {nb n pc : Nat} {rs : List (Option Nat)} {w : Warned} {xs ys : List BItem} {code : List Stm} {ls : List (String × Nat × Nat)}
  {ts : List (String × List Nat × List String)} {t u : At}

theorem Goes.nil {s} : Goes names E V s [] [] [] [] s := ⟨[], rfl, .nil⟩

theorem Goes.append {s code' ls' ts'} (a : Goes names E V s xs code ls ts t) (b : Goes names E V t ys code' ls' ts' u) :
    Goes names E V s (xs ++ ys) (code ++ code') (ls ++ ls') (ts ++ ts') u := by
  obtain ⟨c, h, a⟩ := a
  obtain ⟨c', h', b⟩ := b
  exact ⟨c ++ c', by simp [h, h'], a.append b⟩

theorem Goes.open (t : Goes names E V ⟨ofParts [] :: fs, nb :: bs, nb + 1, n, pc, rs, w⟩ xs code ls ts u) :
    Goes names E V ⟨fs, bs, nb, n, pc, rs, w⟩ (.open :: xs) code ls ts u := by
  obtain ⟨c, h, t⟩ := t
  exact ⟨c, h, Runs.append (g := {}) (.open (s := ⟨fs, bs, nb, n, pc, rs, w⟩)) t⟩

theorem Goes.close {f b} (t : Goes names E V ⟨fs, bs, nb, n, pc, rs, w⟩ xs code ls ts u) :
    Goes names E V ⟨f :: fs, b :: bs, nb, n, pc, rs, w⟩ (.close :: xs) code ls ts u := by
  obtain ⟨c, h, t⟩ := t
  exact ⟨c, h, Runs.append (g := {}) (.close (s := ⟨f :: fs, b :: bs, nb, n, pc, rs, w⟩)) t⟩

theorem Goes.label {l b} (t : Goes names E V ⟨fs, b :: bs, nb, n, pc, rs, w⟩ xs code ls ts u) :
    Goes names E V ⟨fs, b :: bs, nb, n, pc, rs, w⟩ (.label l :: xs) code ((l, b, pc) :: ls) ts u := by
  obtain ⟨c, h, t⟩ := t
  exact ⟨c, h, Runs.append (.label (s := ⟨fs, b :: bs, nb, n, pc, rs, w⟩)) t⟩

theorem Goes.targets {l l'} (t : Goes names E V ⟨fs, bs, nb, n, pc, rs, w⟩ xs code ls ts u) :
    Goes names E V ⟨fs, bs, nb, n, pc, rs, w⟩ (.targets l l' :: xs) code ls ((l, bs, l') :: ts) u := by
  obtain ⟨c, h, t⟩ := t
  exact ⟨c, h, Runs.append (.targets (s := ⟨fs, bs, nb, n, pc, rs, w⟩)) t⟩

/-- How many names a part declares. -/
def Part.size : Part → Nat
  | .range _ _ k _ _ => k
  | .one .. => 1

theorem length_ofParts (qs : List Part) : (ofParts qs).length = qs.foldr (fun p k => p.size + k) 0 := by
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    rw [ofParts_cons, List.length_append, ih, List.foldr_cons]
    cases p <;> simp [Part.frame, Part.size]

theorem Goes.reg {d qs ps n'} (hs : d.space = "reg") (h : regNamesOf d n = .ok (ofParts qs)) (l : n + qs.foldr (fun p k => p.size + k) 0 = n')
    (o : Distinct (ofParts (qs ++ ps)))
    (t : Goes names E V ⟨ofParts (qs ++ ps) :: rest, bs, nb, n', pc, rs, w⟩ xs code ls ts u) :
    Goes names E V ⟨ofParts ps :: rest, bs, nb, n, pc, rs, w⟩ (.decl d :: xs) code ls ts u := by
  obtain ⟨c, e, t⟩ := t
  rw [← length_ofParts] at l
  subst l
  have a : ofParts (qs ++ ps) = ofParts qs ++ ofParts ps := List.flatMap_append
  rw [a] at o t
  exact ⟨c, e, Runs.append (g := {}) (.reg (s := ⟨ofParts ps :: rest, bs, nb, n, pc, rs, w⟩) hs h o.once) t⟩

theorem Goes.var {d qs ps} (hs : (d.space != "reg" && d.space != "param") = true) (h : varFrame V d = ofParts qs)
    (o : Distinct (ofParts (qs ++ ps)))
    (t : Goes names E V ⟨ofParts (qs ++ ps) :: rest, bs, nb, n, pc, rs, w⟩ xs code ls ts u) :
    Goes names E V ⟨ofParts ps :: rest, bs, nb, n, pc, rs, w⟩ (.decl d :: xs) code ls ts u := by
  obtain ⟨c, e, t⟩ := t
  have a : ofParts (qs ++ ps) = ofParts qs ++ ofParts ps := List.flatMap_append
  rw [a, ← h] at o t
  simp only [Bool.and_eq_true, bne_iff_ne] at hs
  exact ⟨c, e, Runs.append (g := {}) (.var (s := ⟨ofParts ps :: rest, bs, nb, n, pc, rs, w⟩) hs.1 hs.2 o.once) t⟩

theorem Goes.param {d qs ps rs'} (hs : d.space = "param") (h : frameVars d ⟨rs, w⟩ = .ok (ofParts qs, ⟨rs', w⟩))
    (o : Distinct (ofParts (qs ++ ps)))
    (t : Goes names E V ⟨ofParts (qs ++ ps) :: rest, bs, nb, n, pc, rs', w⟩ xs code ls ts u) :
    Goes names E V ⟨ofParts ps :: rest, bs, nb, n, pc, rs, w⟩ (.decl d :: xs) code ls ts u := by
  obtain ⟨c, e, t⟩ := t
  have a : ofParts (qs ++ ps) = ofParts qs ++ ofParts ps := List.flatMap_append
  rw [a] at o t
  exact ⟨c, e, Runs.append (g := {}) (.param (s := ⟨ofParts ps :: rest, bs, nb, n, pc, rs, w⟩) hs h o.once) t⟩

/-- A statement, its label resolved. -/
theorem Goes.stmt {sr dep st g o r rs' w' x}
    (h : readStmt table ⟨nameIn fs, sr, false, dep⟩ st ⟨rs, w⟩ = .ok ((g, o, r), ⟨rs', w'⟩)) (e : resolve names ((g, o), bs) = x)
    (t : Goes names ⟨fun _ => none, sr, false, dep⟩ V ⟨fs, bs, nb, n, pc + 1, rs', w'⟩ xs code ls ts u) :
    Goes names ⟨fun _ => none, sr, false, dep⟩ V ⟨fs, bs, nb, n, pc, rs, w⟩ (.stmt st :: xs) (x :: code) ls ts u := by
  obtain ⟨c', e', t⟩ := t
  refine ⟨((g, o), bs) :: c', by simp [e, e'], ?_⟩
  exact Runs.append (.stmt (E := ⟨fun _ => none, sr, false, dep⟩) (s := ⟨fs, bs, nb, n, pc, rs, w⟩) h) t

/-- The whole body, as `readBody` gives it. -/
theorem Goes.body (h : Goes names E V ⟨fs, [0], nb, n, 0, rs, w⟩ xs code ls ts t)
    (hn : ls.map (fun (l, b, _) => (l, b)) ++ ts.map (fun (l, c, _) => (l, c.headD 0)) = names) :
    readBody E V fs n xs nb ⟨rs, w⟩ = .ok ((⟨code.toArray, ls.map (fun (l, b, q) => (s!"{l}@{b}", q)),
      ts.map (fun (l, c, ls) => (s!"{l}@{c.headD 0}", ls.map (keyIn names c)))⟩, t.next, t.nb, t.fs.headD []), ⟨t.rs, t.w⟩) := by
  obtain ⟨c, rfl, h⟩ := h
  obtain ⟨_, h⟩ := h {} rfl
  subst hn
  rw [readBody_eq]
  have h := h []
  rw [List.append_nil] at h
  show ((forIn xs _ (step E V) : DM Loop) ⟨rs, w⟩).bind _ = _
  rw [show (forIn xs ((fs, [0], nb, n, #[], [], []) : Loop) (step E V) : DM Loop) ⟨rs, w⟩ = _ from h]
  simp only [List.forIn_nil, Got.append, List.nil_append]
  show Except.ok (((_ : Body), _), _) = _
  simp only [← List.map_toArray]
  rfl

end Lachesis.Shape
