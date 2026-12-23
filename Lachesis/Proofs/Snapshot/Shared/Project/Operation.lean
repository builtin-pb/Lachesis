import Proofs.Snapshot.Shared.Project.Compile

/-!
# Memory and control instructions in a residual word

A symbolic argument becomes a natural number at the cut. An operation
has one local side condition, independent of surrounding instructions.
Progress is unconditional once that is discharged. At a load the
equation for the returned register belongs to the continuation alone.
-/

namespace Lachesis.Project

open Flow

inductive Request (X : Type)
  | fence (f : Fence)
  | init (atAddr count : X)
  | arrive (sem : Strength (Rd × Wr)) (sp : Win) (atAddr count bytes : X)
  | wait (o : Rd) (sc : Scope) (atAddr phase : X)
  | peer (atAddr rank mapped : X)
  | cancel (dst mb : X) (all : Bool)
  | load (sem : Strength Rd) (sp : Win) (k d : Nat) (atAddr answer : X)
  | status (raw : X) (bit : Nat) (success : Bool)
  | field (raw : X) (bit : Nat)
  deriving Repr, DecidableEq

variable {X Y : Type}

def Request.map (f : X → Y) : Request X → Request Y
  | .fence v => .fence v
  | .init a n => .init (f a) (f n)
  | .arrive v w a n u => .arrive v w (f a) (f n) (f u)
  | .wait o c a q => .wait o c (f a) (f q)
  | .peer a b v => .peer (f a) (f b) (f v)
  | .cancel a b m => .cancel (f a) (f b) m
  | .load o w k d a v => .load o w k d (f a) (f v)
  | .status v k b => .status (f v) k b
  | .field v k => .field (f v) k

namespace Request

variable {L : Type} (e : Env Nat L)

/-- Obligations left after the path, including only the memory and
address checks needed to take a step. -/
def Legal : Request Nat → Prop
  | .fence _ => True
  | .init a n =>
    (∃ l, e.mbar (.sp .shared) a = some l) ∧ ∃ c, mbCount (n % 2^32) = some c
  | .arrive _ sp a n _ =>
    (∃ l, e.mbar sp a = some l) ∧ ∃ c, mbCount (n % 2^32) = some c
  | .wait _ _ a _ => ∃ l, e.mbar (.sp .shared) a = some l
  | .peer a b v => e.mapa a b = some v
  | .cancel a b m => Can e e.start (.tryCancel (.imm a) (.imm b) m)
  | .load _ w k _ a _ => ∃ l, e.elems w k 1 a = some [l]
  | .status v k b => v.testBit k = b
  | .field v k => v.testBit k = true

/-- Keep the multicast as the model's own instruction with the
actual operands, so that it can be interpreted by a transfer lemma
without any code or register-file hypotheses. -/
def Record : Request Nat → StepOut L → State → Prop
  | .fence f, r, _ => r = ⟨[[.fence f]],[]⟩
  | .init a n, r, _ => ∃ l c, e.mbar (.sp .shared) a = some l ∧
      mbCount (n % 2^32) = some c ∧ r = ⟨[[.acc ⟨l,.fresh c⟩]],[]⟩
  | .arrive sem sp a n k, r, _ => ∃ l c v, e.mbar sp a = some l ∧
      mbCount (n % 2^32) = some c ∧
      r = ⟨[[.acc ⟨l,.rmw sem (.mb c.val (k % 2^32 : Nat)) (some .ret) v⟩]],[]⟩
  | .wait o sc a q, r, _ =>
      let test := Cond.parity (Phase.parity.odd q)
      ∃ l v w, e.mbar (.sp .shared) a = some l ∧
      r = ⟨[[.acc ⟨l,.read (.strong .relaxed sc) (.test test) v⟩],
            [.acc ⟨l,.read (.strong o sc) (.wait test) w⟩]],[]⟩
  | .cancel a b m, r, _ => Took e e.start (.tryCancel (.imm a) (.imm b) m) r e.start.adv
  | .load o w k d a _, r, z =>
      ∃ l v n, e.elems w k 1 a = some [l] ∧ Loaded k v n ∧
        r = ⟨[[.acc ⟨l,.read o .ret v⟩]],[]⟩ ∧ z.regs d = some n
  | _, r, _ => r = ⟨[],[]⟩

def Return : Request Nat → State → Prop
  | .load _ _ _ d _ v, z => z.regs d = some v
  | _, _ => True

def law (o : Request Nat) : Law L where
  before := Ready e
  afterStep := fun _ r z => o.Record e r z
  accepts := fun _ _ z => o.Return z

def eval (ρ : Valuation) (o : Request Term) := o.map (Term.eval ρ)

/-- Slot for symbolic inputs. The caller gives names to the
results of address mapping and scalar loads, and values to the
predicates on which the path branches. -/
structure Inputs where
  window : Nat
  reduce : Term → Term := id
  reply : Nat → Term := .var
  test : Nat → Bool := fun _ => false

def exactArg (inp : Inputs) (b : Bank) (x : Src Nat) : Option Term := do
  let some t ← read inp.reduce inp.window b x | none
  return t

def issue (inp : Inputs) (pc : Nat) (i : Instr Nat) (b : Bank) :
    Option (Request Term × Bank) :=
  let arg := exactArg inp b
  match i with
  | .fence v => some (.fence v,b)
  | .mbInit a n => do return (.init (← arg a) (← arg n),b)
  | .arrive v w d a n k => do
    return (.arrive v w (← arg a) (← arg n) (← arg k), b.insert d none)
  | .waitLoop o c d a .parity q [] p false (some hint) => do
    guard (d = p)
    let _ ← read inp.reduce inp.window b hint
    return (.wait o c (← arg a) (← arg q), b.insert d (some (.lit 1)))
  | .mapa d x y => do
    return (.peer (← arg x) (← arg y) (inp.reply pc), b.insert d (some (inp.reply pc)))
  | .tryCancel a m all => do return (.cancel (← arg a) (← arg m) all,b)
  | .ld o w k [d] a => do
    return (.load o w k d (← arg a) (inp.reply pc), b.insert d (some (inp.reply pc)))
  | .clcQuery d raw k none => do
    return (.status (← arg raw) k (inp.test pc), b.insert d (some (.lit (inp.test pc).toNat)))
  | .clcQuery d raw k (some (lo,n)) => do
    let h ← arg raw
    return (.field h k, b.insert d (some (.part h lo n)))
  | _ => none

def config (inp : Inputs) (stop : Nat → Nat → Bool) : Project.Config (Request Term) where
  window := inp.window
  reduce := inp.reduce
  emit := issue inp
  stop := stop

end Request
end Lachesis.Project
