import Proofs.Snapshot.Shared.Decode.Traversal
import Proofs.Snapshot.Shared.Decode.Lookup

/-!
# Linking reductions of successive statements

A check of a segment quantifies over the remaining statements. This
includes preservation of the continuation, such as scope and labels,
on all paths leaving that segment. Only the final continuation maps
branch names through the completed block structure.
-/

namespace Lachesis.TextProof.Reader

open Lean Meta Front

deriving instance ToExpr for PTX.Ty
deriving instance ToExpr for Front.Bind
deriving instance ToExpr for DState

def env (d : Outline) : Names :=
  let used := d.sregs.map fun r => (((PTX.launched.find? (·.2 == r)).map (·.1)).getD "", r)
  { name := fun _ => none, sreg := fun s => used.findIdx? (·.1 == s) }

def calls (d : Outline) : Callees := { module := d.bindings }

abbrev Context := Cursor × DState

def initial (d : Outline) : Context :=
  let args := d.params.map fun v => (v.name,Front.Bind.var v)
  (start [[],args,d.bindings] d.sregs.length, {regs := (List.range d.sregs.length).map some})

def traversal (d : Outline) (s : Context) (bs : List BItem) : Except String Context :=
  (forIn bs s.1 (step (env d) d.V (calls d))).run s.2

def completed (d : Outline) (s : Context) : Except String (Body × Warned) :=
  selection ((finish (env d) d.V (calls d) s.1).run s.2)

/-- A segment takes the given input state to its output state and
does not terminate the traversal early. -/
def Segment (d : Outline) (s t : Context) (xs : List BItem) : Prop :=
  ∀ tail, traversal d s (xs ++ tail) = traversal d t tail

variable {d : Outline} {s t u : Context} {xs ys : List BItem}

theorem Segment.join (x : Segment d s t xs) (y : Segment d t u ys) :
    Segment d s u (xs ++ ys) := by
  intro tail
  rw [List.append_assoc,x _,y _]

theorem Segment.reader {out} (x : Segment d (initial d) t xs) (last : completed d t = out) :
    selection (bodyReader (@readBody) d xs) = out := by
  have done := x []
  rw [List.append_nil] at done
  change traversal d (initial d) xs = .ok t at done
  dsimp only [bodyReader]
  rw [zero]
  change selection ((traversal d (initial d) xs).bind fun state =>
    (finish (env d) d.V (calls d) state.1).run state.2) = out
  rw [done]
  exact last

/-- A successful block leaves the end of its input normally.
Early breaks and errors do not qualify. -/
def advance (d : Outline) : List BItem → Context → Option Context
  | [], c => some c
  | a :: bs, c =>
    match (step (env d) d.V (calls d) a c.1).run c.2 with
    | .ok (.yield j, z) => advance d bs (j,z)
    | _ => none

theorem through (ok : advance d xs s = some t) : Segment d s t xs := by
  induction xs generalizing s with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact fun _ => rfl
  | cons a bs ih =>
    rw [advance] at ok
    cases seen : (step (env d) d.V (calls d) a s.1).run s.2 with
    | error => rw [seen] at ok; cases ok
    | ok pair =>
      obtain ⟨act,z⟩ := pair
      cases act with
      | done => rw [seen] at ok; cases ok
      | yield j =>
        rw [seen] at ok
        intro tail
        rw [List.cons_append,traversal,List.forIn_cons,StateT.run_bind,seen]
        exact ih (s:=(j,z)) ok tail

set_option maxHeartbeats 2400000 in
run_meta do
  specialize `FastStep [`Lachesis.TextProof.Reader,`Lachesis.Front,`Lachesis.PTX]
    ``advance #[``Indexed.Lachesis.Front.readStmt.correct,``parts_ok,``nat_ok,``required_ok,
    ``uniqueNames_ok,``resolve_fast]

set_option maxHeartbeats 2000000 in
run_meta do
  specialize `WithIndex [`FastStep,`Indexed.Lachesis.Front]
    ``FastStep.Lachesis.TextProof.Reader.advance #[``Opcode.lookup_ok]

theorem checked (ok : WithIndex.FastStep.Lachesis.TextProof.Reader.advance d xs s = some t) :
    Segment d s t xs := by
  apply through
  rwa [FastStep.Lachesis.TextProof.Reader.advance.correct,WithIndex.FastStep.Lachesis.TextProof.Reader.advance.correct]

end Lachesis.TextProof.Reader
