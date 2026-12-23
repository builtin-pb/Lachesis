import Proofs.Snapshot.Shared.Project.Respond
import Proofs.Snapshot.Shared.Decode.Quote

/-!
# A checked block with symbolic parameters

Only named registers cross the boundary. The proposal is ordinary data
computed at elaboration. Its equation with the scanner and all statements
about the values of the parameters are checked separately.
-/

namespace Lachesis.Project

open Flow

deriving instance Lean.ToExpr for Flow.Term
deriving instance Lean.ToExpr for Request
deriving instance Lean.ToExpr for Word
deriving instance Lean.ToExpr for Result

abbrev Residual := Result (Request Term)

structure Block where
  pc : Nat
  inputs : Fields
  outputs : List Nat
  bound : Nat
  stop : Nat → Nat → Bool
  args : Request.Inputs

def Block.check (p : Block) (code : Array Line) : Option Residual :=
  scan (Request.config p.args p.stop) code p.outputs p.bound p.pc (initial p.inputs)

def propose (text : String) (p : Block) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok d := Front.decodeKernelText text | throwError "cannot decode input"
  let some r := p.check d.body.toArray | throwError "unresolved block at {p.pc}"
  return Lean.toExpr r

variable {A B L : Type} {e : Env Nat L} {ρ : Valuation} {s : State}

def Word.map (f : A → B) : Word A → Word B
  | .done n => .done n
  | .call n a w => .call n (f a) (map f w)

theorem Word.expand_map (w : Word A) (g : A → B) (q : Law L) (f : B → Law L) :
    (w.map g).expand q f = w.expand q (fun a => f (g a)) := by
  induction w <;> simp [map,expand, *]

theorem Word.all_map (w : Word A) (g : A → B) (p : B → Prop) :
    (w.map g).All p ↔ w.All (fun a => p (g a)) := by
  induction w <;> simp [map,All, *]

abbrev Values := List (Nat × Option Nat)

def values (ρ : Valuation) (xs : Fields) : Values :=
  xs.map fun ⟨d,v⟩ => (d,v.map (Term.eval ρ))

def Has (s : State) : Values → Prop
  | [] => True
  | (d,none) :: xs => (∃ n, s.regs d = some n) ∧ Has s xs
  | (d,some n) :: xs => s.regs d = some n ∧ Has s xs

def Entry (pc : Nat) (vs : Values) (s : State) : Prop :=
  s.pc = pc ∧ s.fault = false ∧ Has s vs

theorem has_values {xs : Fields} : Has s (values ρ xs) ↔ FitsFields ρ xs s := by
  induction xs with
  | nil => simp [values,Has,FitsFields]
  | cons x xs ih =>
    obtain ⟨d,_|t⟩ := x
    · change ((∃ n, s.regs d = some n) ∧ Has s (values ρ xs)) ↔ _
      rw [ih]
      simp [FitsFields,or_imp,forall_and]
    · change (s.regs d = some (t.eval ρ) ∧ Has s (values ρ xs)) ↔ _
      rw [ih]
      simp [FitsFields,or_imp,forall_and]

theorem entry_iff {pc : Nat} {xs : Fields} : Entry pc (values ρ xs) s ↔ At ρ pc xs s := by
  simp only [Entry,At,has_values]

abbrev Script := Word (Request Nat)

def script (ρ : Valuation) (z : Residual) : Script :=
  z.w.map (Request.eval ρ)

def laws (e : Env Nat L) (w : Script) : List (Law L) :=
  w.expand (quiet e) (Request.law e)

theorem Block.run {p : Block} {z : Residual} {w : Script} {pc : Nat} {vs : Values}
    (hw : p.args.window = e.window) (hs : Sound ρ p.args.reduce)
    (hc : p.check e.code.toArray = some z)
    (calls : script ρ z = w) (out : z.pc = pc) (live : values ρ z.fields = vs)
    (ok : w.All (Request.Legal e)) (start : Entry p.pc (values ρ p.inputs) s) :
    chain e (laws e w) (Entry pc vs) s := by
  subst pc vs w
  rw [entry_iff] at start
  unfold script at ok
  rw [Word.all_map] at ok
  rw [laws,script,Word.expand_map]
  have c := derive hw hs (Request.correct (stop := p.stop) hw hs)
    (n := p.bound) (out := p.outputs) hc ok start
  exact chain_mono c fun _ h => entry_iff.mpr h

end Lachesis.Project
