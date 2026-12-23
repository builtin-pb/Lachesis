import Proofs.Snapshot.Shared.Decode.Segment

/-!
# Reading inside a fixed outer scope

After the top-level declarations, no instruction can change those
bindings. Check their index once. A block can still open a new scope
and shadow any name. Closing the fixed scope, or declaring another
name in it, would fail this particular check.
-/

namespace Lachesis.TextProof.Reader

open Front

def outside (outer : List Frame) (s : Context) : Context :=
  (((s.1.1 ++ outer),s.1.2),s.2)

def enter (d : Outline) (a : BItem) (s : Context) : Option Context :=
  match (step (env d) d.V (calls d) a s.1).run s.2 with
  | .ok (.yield c, z) => some (c,z)
  | _ => none

def binders (fs : List Frame) := fun x : String => fs.findSome? (Frame.named · x)

def cached (t : List Dictionary) (x : String) := t.findSome? (consult · x)

theorem lookup_cached (fs : List Frame) : cached (fs.map directory) = binders fs := by
  funext x
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold cached binders at *
    simp only [List.map_cons,List.findSome?_cons,consult_ok,ih]

private def statement (d : Outline) (getName : String → Option Front.Bind)
    (st : Stmt) (s : Context) : Option Context :=
  let (fs,blocks,nb,n,lits,code,ls,ts,ks,kt) := s.1
  let names := { env d with name := getName }
  match (readStmt table names st).run s.2 with
  | .error _ => none
  | .ok ((g,o,r),z) => some ((fs,blocks,nb,n,lits ++ r.lits,
      code.push ((g,o),some blocks),ls,ts,ks,kt),z)

set_option maxHeartbeats 1200000 in
private theorem atStatement (d : Outline) (st : Stmt) (s : Context) :
    enter d (.stmt st) s = statement d (binders s.1.1) st s := by
  obtain ⟨⟨fs,blocks,nb,n,lits,code,ls,ts,ks,kt⟩,z⟩ := s
  unfold enter step
  dsimp only
  cases h : callOf st
  all_goals
    simp only [calls,Option.bind_none,Option.bind_some,List.lookup_nil,Option.map_none,
      StateT.run_bind,statement]
    unfold binders
    cases h : (readStmt table {env d with name := fun x => fs.findSome? (Frame.named · x)} st).run z with
    | error => rfl
    | ok x => obtain ⟨⟨g,o,r⟩,z'⟩ := x; rfl

private def localDecl (a : Decl) (s : Context) : Option Context :=
  let (fs,blocks,nb,n,lits,code,ls,ts,ks,kt) := s.1
  match fs with
  | [] => none
  | f::fs =>
    if a.space == "reg" then
      match regNamesOf a n with
      | .error _ => none
      | .ok bs =>
        let fr := bs ++ f
        match (Frame.once (m := DM) fr).run s.2 with
        | .error _ => none
        | .ok (_,z) => some ((fr :: fs,blocks,nb,n+bs.length,lits,code,ls,ts,ks,kt),z)
    else none

private def short (d : Outline) (g : String → Option Front.Bind)
    (a : BItem) (s : Context) : Option Context :=
  match a with
  | .stmt st => statement d (fun x => (binders s.1.1 x).or (g x)) st s
  | .close => if s.1.1.isEmpty then none else enter d a s
  | .decl x => localDecl x s
  | _ => enter d a s

set_option maxHeartbeats 1600000 in
private theorem restore {d : Outline} {fs : List Frame} {a : BItem} {s t : Context}
    (ok : short d (binders fs) a s = some t) :
    enter d a (outside fs s) = some (outside fs t) := by
  obtain ⟨⟨locals,blocks,nb,n,lits,code,ls,ts,ks,kt⟩,z⟩ := s
  cases a with
  | «open» | targets | label =>
    obtain rfl := Option.some.inj ok
    rfl
  | close =>
    cases locals with
    | nil => cases ok
    | cons f locals =>
      obtain rfl := Option.some.inj ok
      rfl
  | stmt st =>
    rw [atStatement]
    simp only [short,statement,binders,outside] at ok ⊢
    unfold binders
    simp only [List.findSome?_append]
    split at ok <;> try contradiction
    cases ok
    rfl
  | decl x =>
    cases locals with
    | nil => cases ok
    | cons f locals =>
      simp only [short,localDecl] at ok
      split at ok <;> try contradiction
      rename_i reg
      split at ok <;> try contradiction
      rename_i bs good
      split at ok <;> try contradiction
      rename_i arg z' seen
      cases arg
      cases ok
      unfold enter step
      dsimp only [outside]
      rw [reg]
      simp only [ite_true,good]
      let cur : Cursor := ((bs ++ f) :: (locals ++ fs),blocks,nb,n+bs.length,lits,code,ls,ts,ks,kt)
      change (match ((Frame.once (m := DM) (bs ++ f)).run z).bind fun p =>
          Except.ok (ForInStep.yield cur,p.2) with
        | .ok (.yield c,z) => some (c,z)
        | _ => none) = _
      rw [seen]
      rfl

def inside (d : Outline) (g : String → Option Front.Bind) : List BItem → Context → Option Context
  | [], s => some s
  | it :: xs, s => (short d g it s).bind (inside d g xs)

theorem lift_inside {d : Outline} {fs : List Frame} {xs : List BItem} {s t : Context}
    (ok : inside d (binders fs) xs s = some t) :
    Segment d (outside fs s) (outside fs t) xs := by
  apply through
  induction xs generalizing s with
  | nil => obtain rfl := Option.some.inj ok; rfl
  | cons a xs ih =>
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    have h := restore one
    unfold enter at h
    rw [advance]
    split at h <;> try contradiction
    rename_i c z e
    rw [e]
    change advance d xs (c,z) = _
    rw [Option.some.inj h]
    exact ih rest

open Lean Meta

def runCached (d : Outline) (dict : List Dictionary) (xs : List BItem) (s : Context) :=
  inside d (cached dict) xs s

set_option maxHeartbeats 2500000 in
run_meta do
  specialize `Scope [`Lachesis.TextProof.Reader,`Lachesis.TextProof.consult,`Lachesis.Front,`Lachesis.PTX]
    ``runCached #[``Indexed.Lachesis.Front.readStmt.correct,``parts_ok,``nat_ok,``required_ok,``uniqueNames_ok,``resolve_fast]

set_option maxHeartbeats 2200000 in
run_meta do
  specialize `IndexedScope [`Scope,`Indexed.Lachesis.Front]
    ``Scope.Lachesis.TextProof.Reader.runCached #[``Opcode.lookup_ok]

theorem inScope {d : Outline} {fs : List Frame} {dict : List Dictionary} {xs : List BItem} {s t : Context}
    (computed : fs.map directory = dict)
    (ok : IndexedScope.Scope.Lachesis.TextProof.Reader.runCached d dict xs s = some t) :
    Segment d (outside fs s) (outside fs t) xs := by
  rw [← IndexedScope.Scope.Lachesis.TextProof.Reader.runCached.correct,
    ← Scope.Lachesis.TextProof.Reader.runCached.correct,runCached,← computed,lookup_cached] at ok
  exact lift_inside ok

end Lachesis.TextProof.Reader
