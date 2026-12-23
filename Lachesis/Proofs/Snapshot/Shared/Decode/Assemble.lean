import Proofs.Snapshot.Shared.Decode.Index

/-!
# Checking the whole body without repeated prefix copies

Use the front end's own iteration with empty buffers, then append
its output to the prefix. Positions emitted in that iteration are
relative to that empty buffer. Offset them by the known length of the
prefix. The induction covers early exit as well as failure of a loop
check. The final continuation uses the original two arrays.
-/

namespace Lachesis.TextProof.Assembly

open Lean Meta Front

abbrev Cursor := Array Line × Array Nat × Nat

/-- Extract the transition. The equation below verifies that it is
the one used by the original traversal. -/
noncomputable def step : Array Stm → List (String × Nat) →
    Nat → Cursor → Except String (ForInStep Cursor) := by_elab
  let .defnInfo d ← getConstInfo ``bodyLines | throwError "missing assembler"
  lambdaTelescope d.value fun xs b => do
    let b ← zetaReduce b
    let some loop := b.find? fun e => e.isAppOf ``ForIn.forIn | throwError "missing traversal"
    mkLambdaFVars xs loop.appArg!

def finish (s : Cursor) : List Line × Array Nat := (s.1.toList,s.2.1)

theorem decompose (a : Array Stm) (ls : List (String × Nat)) :
    bodyLines a ls =
    (do let s ← forIn [0:a.size] (#[],#[],0) (step a ls); pure (finish s)) := by
  rfl

def over {α β : Type} (f : α → β) : ForInStep α → ForInStep β
  | .done x => .done (f x)
  | .yield x => .yield (f x)

private theorem liftLoop {α β : Type} (decode : β → α)
    (slow : Nat → α → Except String (ForInStep α))
    (fast : Nat → β → Except String (ForInStep β))
    (lift : ∀ i s, slow i (decode s) = (fast i s).map (over decode))
    (xs : List Nat) (s : β) :
    forIn xs (decode s) slow = (forIn xs s fast).map decode := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons,List.forIn_cons,lift]
    cases fast i s with
    | error => rfl
    | ok action =>
      cases action with
      | done => rfl
      | yield b => exact ih b

/-- Lists in reverse order. The next position is kept in the
accumulator to avoid repeatedly measuring the entire prefix. -/
structure Saved where
  lines : List Line
  positions : List Nat
  next : Nat
  cursor : Nat
  count : lines.length = next

def start : Saved := ⟨[],[],0,0,rfl⟩

def expand (s : Saved) : Cursor :=
  (s.lines.reverse.toArray,s.positions.reverse.toArray,s.cursor)

def record (s : Saved) (part : Cursor) : Saved :=
  let ls := part.1.toList
  let ps := part.2.1.toList
  ⟨ls.reverse ++ s.lines, ps.reverse.map (s.next + ·) ++ s.positions,
    s.next + ls.length, part.2.2, by simp [ls,s.count,Nat.add_comm]⟩

private theorem append_step (a : Array Stm) (ls : List (String × Nat)) (i : Nat) (s : Saved) :
    step a ls i (expand s) =
      ((step a ls i (#[],#[],s.cursor)).map (over (record s))).map (over expand) := by
  unfold step
  simp only [show (expand s).2.2 = s.cursor from rfl]
  cases a[s.cursor]? with
  | none =>
    simp [pure,Except.pure,Except.map,over,expand,record]
  | some row =>
    obtain ⟨g,o⟩ := row
    cases h : (if ls.any (·.2 == s.cursor)
        then loopAt a (fun l => ls.lookup l) (fun q => ls.any (·.2 == q)) s.cursor
        else none) with
    | some pair =>
      obtain ⟨is,n⟩ := pair
      simp [pure,Except.pure,Except.map,over,expand,record,s.count]
    | none =>
      simp [pure,Except.pure,Except.map,over,expand,record,s.count]

/-- Factor the statement-at-label predicate out of the transition.
Equality by reduction checks the substitution at both call sites. -/
noncomputable def checked : Array Stm → List (String × Nat) → (Nat → Bool) →
    Nat → Cursor → Except String (ForInStep Cursor) := by_elab
  let .defnInfo d ← getConstInfo ``step | throwError "missing step"
  let ty ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
  lambdaBoundedTelescope d.value 2 fun xs body => do
    withLocalDeclD `test ty fun test => do
      let next := body.replace fun e => do
        guard (e.isAppOfArity ``List.any 3 && e.appFn!.appArg! == xs[1]!)
        let .lam _ _ rel _ := e.appArg! | none
        guard (rel.isAppOf ``BEq.beq && !rel.appArg!.hasLooseBVar 0)
        return mkApp test (rel.appArg!.lowerLooseBVars 1 1)
      mkLambdaFVars (xs.push test) next

theorem checked_ok (a : Array Stm) (ls : List (String × Nat)) :
    step a ls = checked a ls (Index.labelled ls) := by
  rw [← Index.labelled_ok]
  rfl

set_option maxHeartbeats 800000 in
run_meta specialize `Fetch [`Lachesis.TextProof.Assembly,`Lachesis.Front] ``checked #[``Index.entry_ok,``target_ok]

noncomputable def put (a : Array Stm) (ls : List (String × Nat)) (i : Nat) (s : Saved) :
    Except String (ForInStep Saved) :=
  (Fetch.Lachesis.TextProof.Assembly.checked a ls (Index.labelled ls) i (#[],#[],s.cursor)).map (over (record s))

noncomputable def lines (a : Array Stm) (ls : List (String × Nat)) :
    Except String (List Line × Array Nat) := do
  let s ← forIn (List.range' 0 a.size) start (put a ls)
  pure (finish (expand s))

theorem lines_ok : bodyLines = lines := by
  funext a ls
  have lift : ∀ i s, step a ls i (expand s) = (put a ls i s).map (over expand) := by
    intro i s
    rw [append_step,checked_ok,put,← Fetch.Lachesis.TextProof.Assembly.checked.correct]
  have loop := liftLoop expand (step a ls) (put a ls) lift (List.range' 0 a.size) start
  rw [decompose,Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  change (do let s ← forIn (List.range' 0 a.size) (expand start) (step a ls); pure (finish s)) = _
  rw [loop]
  unfold lines
  cases forIn (List.range' 0 a.size) start (put a ls) <;> rfl

run_meta specialize `Assembled [`Lachesis.Front] ``codeOf #[``lines_ok,``Index.position_ok,``uniqueLabels_ok,``target_ok]

end Lachesis.TextProof.Assembly
