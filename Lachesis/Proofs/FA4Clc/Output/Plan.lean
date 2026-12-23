import Proofs.FA4Clc.Matrix.Execution
import Proofs.FA4Clc.Routing.Staging
import Proofs.FA4Clc.Write.Step
import Proofs.FA4.Staging.Vector
import Proofs.FA4.Staging.Window
import Proofs.Kit.Warp.Lanes

/-!
# The correction stores and the output warp

A correction lane writes sixteen vectors per half. For two of
the four vectors in each group it can take a separate path that
stores zeros. Both paths use the same swizzled addresses. The
epilogue warp reads a half in two tensor copies.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread)
open FA4.Staging (vectorBase)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}

def tail (w : Work ℓ) (i pc : Nat) : Point := ⟨i+1,1+w.extra i,pc⟩

def vectorPC (g r : Nat) (zero : Bool) :=
  5911+353*g+84*(r/4)+r%2+
    (if r%4 < 2 then if zero then 36 + (if 12 ≤ r then 1 else 0) else 0
     else 46 + (if 14 ≤ r then 1+g else 0))

def vectors : List (Nat × Nat × Nat) :=
  (List.range 2).flatMap fun g => (List.range 16).flatMap fun r =>
    [false,true].map fun z => (vectorPC g r z,g,r)

def storePC (g u : Nat) := 249+8*g+(if u = 0 then 0 else 3-g)

def stores : List Nat := [249,252,257,259]

def proxy : Ev Loc := .fence (.proxy (.sp .shared))

def marks : List (Nat × Ev Loc) :=
  (List.range 2).flatMap fun g =>
    [(6212+354*g,proxy),(253+7*g,.commitGroup true),
     (261+4*g,.asyncWait (.groupRead (1-g))),(262+4*g,proxy)]

def marker : Flow.Line → Option (Ev Loc)
  | (none,.fence f) => some (.fence f)
  | (none,.groupCommit b) => some (.commitGroup b)
  | (none,.asyncWait a) => some (.asyncWait a)
  | _ => none

def watch : Watch where
  sources
    | .st .weak (.sp .shared) 4 a [_,_,_,_] => some [a,.reg 0]
    | _ => none
  allow _ pc line xs :=
    match line.2,xs with
    | .st .weak (.sp .shared) 4 _ [_,_,_,_],[a,t] =>
      t/128 == 2 && (vectors.lookup pc).any fun (g,r) => a == 1024+vectorBase t g r
    | .shfl ..,_ => true
    | _,[] => true
    | _,_ => false

/-- The part of the path before a vector, including the beginning
of the alternate arm if there is one. -/
def pending (g r pc : Nat) :=
  5873+352*g ≤ pc &&
    (pc ≤ vectorPC g r false ||
     (vectorPC g r true - r%2 ≤ pc && pc ≤ vectorPC g r true))

def crosses (g r pc : Nat) := pc == vectorPC g r false || pc == vectorPC g r true

def path (body : List Flow.Line) (g r : Nat) :=
  body.zipIdx.all fun ((guard,op),pc) =>
    !pending g r pc || crosses g r pc || (Warp.succs pc guard op).all (pending g r)

def code (d : KDecoded) :=
  d.sregs[0]? == some (.tid .x) &&
  d.body.all (fun line => !(Instr.dsts line.2).contains 0) &&
  marks.all (fun (pc,e) => (d.body[pc]?.bind marker) == some e) &&
  vectors.all (fun (pc,g,r) =>
    vectors.lookup pc == some (g,r) &&
    d.body[pc]?.any (fun line => line matches (none,.st .weak (.sp .shared) 4 _ [_,_,_,_]))) &&
  (List.range 2).all (fun g => (List.range 16).all (path d.body g))

/-- The observations used from one lane's trace. -/
structure Chart (w : Work ℓ) (d : KDecoded) (f : Profile ℓ runs) : Prop where
  prior : ∀ {t p s}, Routing.Site w f t p s → f.Prior d t p
  extra : ∀ {t : Thread ℓ} {i pc}, t.1 = w.home → i ≤ w.stream.extra →
    (t.2.val/128 = 2 ∧ pc ∈ [6212,6566] ∨ t.2.val/32 = 13 ∧ pc ∈ [253,260,261,262,265,266]) →
    f.Prior d t (tail w i pc)
  position : ∀ {t : Thread ℓ} {n}, t.1 = w.home → n < (runs t).length →
    let pc := (f.pos t n).pc
    (t.2.val/128 = 2 ∧ 5873 ≤ pc ∧ pc ≤ 6566 ∨ t.2.val/32 = 13 ∧ pc ∈ stores) →
    ∃ i, i ≤ w.stream.extra ∧ f.pos t n = tail w i pc

structure Context {d : KDecoded} {E : Type} (w : Work ℓ) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  run : Matrix.Execution w f tape G
  block : ℓ.block = (512,1,1)
  flow : Routing.Handoffs f (Routing.Site w f) G
  chart : Chart w d f
  code : code d
  observed : watch.Passes tape

end Lachesis.FA4Clc.Proof.Output
