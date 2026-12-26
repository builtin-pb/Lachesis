import Kernels.Cast.Pipeline.Bank
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Copy

/-! # What a line of a loop-free kernel does

An act is one line of a thread's path with its operands evaluated: a transfer, a fence, a step of a barrier, an end of
an asynchronous copy, or a computation. A line's result that nothing on the path determines (what a load returns, or a
value PTX leaves open) is named by the line. `emit` reads an instruction as an act on symbolic registers; `Record` says
what a step of it emits, and `Legal` what makes it have one. -/

namespace Lachesis.Pipeline
open Flow

inductive Act (X : Type)
  | quiet
  /-- A computation whose value PTX may leave open: the line's result. -/
  | alu (o : AluOp) (xs : List X)
  | load (sp : Win) (k : Nat) (a : X)
  | store (sp : Win) (k : Nat) (a v : X)
  /-- `atom.relaxed.gpu.global` on four bytes. -/
  | raise (o : AluOp) (a b : X)
  | fence (f : Fence)
  /-- `bar.sync 0`. -/
  | bar
  /-- `shfl.sync.down` by `n` lanes over the whole warp. -/
  | shuffle (n : Nat) (a : X)
  | init (a n : X)
  | arrive (a tx : X)
  /-- An acquiring wait loop for an mbarrier's first phase. -/
  | wait (a : X)
  | inval (a : X)
  /-- A bulk copy into shared memory that completes on an mbarrier. -/
  | fill (dst src n mb : X)
  /-- A bulk copy out of shared memory in the thread's open group. -/
  | drain (dst src n : X)
  | commit
  | settle (w : AsyncWait)
  | exit
  deriving DecidableEq, Repr

namespace Act

def map {X Y : Type} (f : X → Y) : Act X → Act Y
  | quiet => quiet
  | alu o xs => alu o (xs.map f)
  | load sp k a => load sp k (f a)
  | store sp k a v => store sp k (f a) (f v)
  | raise o a b => raise o (f a) (f b)
  | fence v => fence v
  | bar => bar
  | shuffle n a => shuffle n (f a)
  | init a n => init (f a) (f n)
  | arrive a t => arrive (f a) (f t)
  | wait a => wait (f a)
  | inval a => inval (f a)
  | fill d s n m => fill (f d) (f s) (f n) (f m)
  | drain d s n => drain (f d) (f s) (f n)
  | commit => commit
  | settle w => settle w
  | exit => exit

/-- The act is a rendezvous of the thread's warp. -/
def meets {X : Type} : Act X → Bool
  | bar | shuffle .. => true
  | _ => false

variable {L : Type} (e : Env Nat L) (s : State) (y : Nat)

/-- What a step of the act emits from state `s`, the line's result being `y`. -/
def Record : Act Nat → StepOut L → Prop
  | quiet, r => r = ⟨[],[]⟩
  | alu o xs, r => r = ⟨[],[]⟩ ∧ o.gives xs y
  | load sp k a, r => ∃ fp v, e.bytes sp k k a = some fp ∧ Loaded k v y ∧ r = ⟨[[.acc ⟨fp,.read .weak .ret v⟩]],[]⟩
  | store sp k a v, r => ∃ fp, e.bytes sp k k a = some fp ∧ r = ⟨[[.acc ⟨fp,.write .weak (v % 2^(8*k))⟩]],[]⟩
  | raise o a b, r => ∃ fp v, e.bytes (.sp .global) 4 4 a = some fp ∧
      r = ⟨[[.acc ⟨fp,.rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu o) [b % 2^32] 4) (some .ret) v⟩]],[]⟩
  | fence f, r => r = ⟨[[.fence f]],[]⟩
  | bar, r => ∃ mt u v, r = ⟨syncEvs e s full 0 false mt ++ barEvs (e.bar 0) (0,none) 0 e.ctaSize (weight e) true u v,[]⟩
  | shuffle n a, r => ∃ mt : Told, r = ⟨syncEvs e s full (a % 2^32) false mt,[]⟩ ∧
      ∃ o, mt.ins ⟨(shflSrc .down e.lane n 31).1 % 32,Nat.mod_lt _ (by decide)⟩ = some o ∧ y = o.arg
  | init a n, r => ∃ fp c, e.mbar (.sp .shared) a = some fp ∧ mbCount (n % 2^32) = some c ∧ r = ⟨[[.acc ⟨fp,.fresh c⟩]],[]⟩
  | arrive a t, r => ∃ fp v, e.mbar (.sp .shared) a = some fp ∧
      r = ⟨[[.acc ⟨fp,.rmw (.strong (.relaxed,.release) .cta) (.mb 1 ((t % 2^32 : Nat) : Int)) (some .ret) v⟩]],[]⟩
  | wait a, r => ∃ fp v w, e.mbar (.sp .shared) a = some fp ∧
      r = ⟨[[.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity false)) v⟩],
            [.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity false)) w⟩]],[]⟩
  | inval a, r => ∃ fp v, e.mbar (.sp .shared) a = some fp ∧ r = ⟨[[.acc ⟨fp,.rmw .weak .inval none v⟩]],[]⟩
  | fill dst src n mb, r => ∃ ls ld lm v w, e.bytes (.sp .global) 16 (n % 2^32) src = some ls ∧
      e.bytes (.sp .shared) 16 (n % 2^32) dst = some ld ∧ e.bytes (.sp .shared) 8 8 mb = some lm ∧
      r = tileRec ls ld lm [] (n % 2^32) v w
  | drain dst src n, r => ∃ ls ld v, e.bytes (.sp .shared) 16 (n % 2^32) src = some ls ∧
      e.bytes (.sp .global) 16 (n % 2^32) dst = some ld ∧ r = storeRec ls ld v
  | commit, r => r = ⟨[[.commitGroup true]],[]⟩
  | settle w, r => r = ⟨[[.asyncWait w]],[]⟩
  | exit, r => r = ⟨[[.exit]],[]⟩

/-- The act has a step: its addresses name bytes. -/
def Legal : Act Nat → Prop
  | load sp k a | store sp k a _ => (e.bytes sp k k a).isSome
  | raise _ a _ => (e.bytes (.sp .global) 4 4 a).isSome
  | init a n => (e.mbar (.sp .shared) a).isSome ∧ (mbCount (n % 2^32)).isSome
  | arrive a _ | wait a | inval a => (e.mbar (.sp .shared) a).isSome
  | fill dst src n mb => n % 2^32 % 16 = 0 ∧ (e.bytes (.sp .global) 16 (n % 2^32) src).isSome ∧
      (e.bytes (.sp .shared) 16 (n % 2^32) dst).isSome ∧ (e.bytes (.sp .shared) 8 8 mb).isSome
  | drain dst src n => n % 2^32 % 16 = 0 ∧ (e.bytes (.sp .shared) 16 (n % 2^32) src).isSome ∧
      (e.bytes (.sp .global) 16 (n % 2^32) dst).isSome
  | _ => True

end Act

/-- An operand whose value is known. -/
def arg (reduce : Term → Term) (b : Regs) (x : Src Nat) : Option Term := (operand reduce 0 b x).join

/-- An instruction's act and the values it leaves in registers. -/
def emit (reduce : Term → Term) (p : Nat) (b : Regs) : Instr Nat → Option (Act Term × List (Nat × Value))
  | .alu o d xs => do
    guard (xs.length = o.arity)
    if detOp o then
      let vs ← xs.mapM (operand reduce 0 b)
      return (.quiet, [(d, compute reduce o vs)])
    guard (o.supports AluOp.bounded)
    return (.alu o (← xs.mapM (arg reduce b)), [(d, some (.var p))])
  | .bra _ => some (.quiet, [])
  | .ld .weak sp k [d] a => do return (.load sp k (← arg reduce b a), [(d, some (.var p))])
  | .st .weak sp k a [x] => do return (.store sp k (← arg reduce b a) (← arg reduce b x), [])
  | .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4 (.alu o) d a [x] => do
    guard (o.arity = 2)
    return (.raise o (← arg reduce b a) (← arg reduce b x), [(d, some (.var p))])
  | .fence f => some (.fence f, [])
  | .bar (.imm 0) (.imm 0) .sync => some (.bar, [])
  | .shfl .down d q a (.imm n) (.imm 31) (.imm m) => do
    guard (m = full ∧ d ≠ q)
    return (.shuffle n (← arg reduce b a), [(d, some (.var p)), (q, none)])
  | .mbInit a n => do return (.init (← arg reduce b a) (← arg reduce b n), [])
  | .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) d a (.imm 1) t => do
    return (.arrive (← arg reduce b a) (← arg reduce b t), [(d, none)])
  | .waitLoop .acquire .cta d a .parity q [(.selp, u, [.imm 1, .imm 0, .reg d']), (.setp .eq 32 false, v, [.reg u', .imm 0])] v' true none => do
    guard (d' = d ∧ u' = u ∧ v' = v ∧ arg reduce b q = some (.lit 0))
    return (.wait (← arg reduce b a), [(d, none), (u, none), (v, none)])
  | .mbInval a => do return (.inval (← arg reduce b a), [])
  | .cpBulk (.sp .shared) (.sp .global) dst src (.bytes n) (some mb) none false => do
    return (.fill (← arg reduce b dst) (← arg reduce b src) (← arg reduce b n) (← arg reduce b mb), [])
  | .cpBulk (.sp .global) (.sp .shared) dst src (.bytes n) none none false => do
    return (.drain (← arg reduce b dst) (← arg reduce b src) (← arg reduce b n), [])
  | .groupCommit true => some (.commit, [])
  | .asyncWait w => some (.settle w, [])
  | .exit => some (.exit, [])
  | _ => none

/-- The register a line's named result is left in. -/
def reply : Instr Nat → Option Nat
  | .alu o d _ => if detOp o then none else some d
  | .ld _ _ _ [d] _ | .atom _ _ _ _ d _ _ | .shfl _ d _ _ _ _ _ => some d
  | _ => none

/-- Where a line goes after a step. -/
def next (size p : Nat) : Instr Nat → Nat
  | .bra t => t
  | .exit => size
  | _ => p + 1

def leave (b : Regs) (vs : List (Nat × Value)) : Regs := vs.foldl (fun b (d, v) => b.insert d v) b

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Regs} {s s' : State} {r : StepOut L}
  {reduce : Term → Term} {i : Instr Nat} {a : Act Term} {vs : List (Nat × Value)} {x : Src Nat} {t : Term}

theorem arg_ok (hw : e.window = 0) (hs : Sound ρ reduce) (h : Models ρ b s) (he : arg reduce b x = some t) :
    s.val e x = some (t.eval ρ) := by
  unfold arg at he
  obtain ⟨v,hv,rfl⟩ : ∃ v, operand reduce 0 b x = some v ∧ v = some t := by
    cases hr : operand reduce 0 b x <;> simp_all
  rw [← hw] at hv
  obtain ⟨n,hn,hf⟩ := h.operand hs hv
  rw [hn,fits_term.mp hf]

theorem args_ok (hw : e.window = 0) (hs : Sound ρ reduce) (h : Models ρ b s) {xs : List (Src Nat)} {ts : List Term}
    (he : xs.mapM (arg reduce b) = some ts) : xs.mapM (s.val e) = some (ts.map (Term.eval ρ)) := by
  induction xs generalizing ts with
  | nil => cases he; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at he
    obtain ⟨t,ht,us,hu,rfl⟩ := he
    simp [arg_ok hw hs h ht,ih hu]

end Lachesis.Pipeline
