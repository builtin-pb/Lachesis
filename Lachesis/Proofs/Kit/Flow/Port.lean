import Proofs.Kit.Flow.Silent

/-!
# Instruction operands at an effectful step

A port specifies which inputs to evaluate exactly, which merely need to have a value, and the registers to annotate at the continuation. It grants no step and assigns no effects. A proof using a port must discharge both directions for the actual `Instr.step`.
-/

namespace Lachesis.Flow

/-- The static operands retained after reading the instruction's sources. -/
inductive Tag
  | load (sp : Win) (k count : Nat)
  | store (sp : Space) (k count : Nat)
  | prefetchMap
  | shuffle
  | elect
  | ballot
  | barWarp
  | fence (f : Fence)
  | init
  | arrive
  | parity
  | bar (wait : Bool)
  | groupCommit (bulk : Bool)
  | asyncWait (a : AsyncWait)
  | loadBox
  | storeBox
  | commit
  | alloc
  | dealloc
  | relinquish
  | tcLd (n : Nat)
  | tcSt (n : Nat)
  | tcWait (store : Bool)
  | mma (o : Nat) (aT : Option Nat)
  | setmaxnreg
  | exit
  deriving DecidableEq, Repr

structure Port where
  tag : Tag
  inputs : List (Src Nat) := []
  data : List (Src Nat) := []
  outputs : List Nat := []
  deriving DecidableEq, Repr

def port : Instr Nat → Option Port
  | .ld .weak sp k ds a => some ⟨.load sp k ds.length, [a], [], ds⟩
  | .st .weak (.sp sp) k a xs => some ⟨.store sp k xs.length, [a], xs, []⟩
  | .prefetchMap src => some { tag := .prefetchMap, inputs := [src] }
  | .shfl .idx d p a (.imm 0) (.imm 31) (.imm m) =>
    if m = full then some ⟨.shuffle, [a], [], [d,p]⟩ else none
  | .elect d p (.imm m) => if m = full then some ⟨.elect, [], [], [d,p]⟩ else none
  | .vote .ballot d a false (.imm m) => if m = full then some ⟨.ballot, [], [a], [d]⟩ else none
  | .barWarp (.imm m) => if m = full then some { tag := .barWarp } else none
  | .fence f => some { tag := .fence f }
  | .mbInit a n => some { tag := .init, inputs := [a,n] }
  | .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) d a n tx =>
    some ⟨.arrive, [a,n,tx], [], [d]⟩
  | .waitLoop .acquire .cta d a .parity q [] p false hint =>
    if d = p then some ⟨.parity, [a,q], hint.toList, [d]⟩ else none
  | .bar b n .sync => some { tag := .bar true, inputs := [b,n] }
  | .bar b n .arrive => some { tag := .bar false, inputs := [b,n] }
  | .groupCommit k => some { tag := .groupCommit k }
  | .asyncWait a => some { tag := .asyncWait a }
  | .cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false =>
    some { tag := .loadBox, inputs := dst :: src :: mb :: cs }
  | .cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false =>
    some { tag := .storeBox, inputs := dst :: src :: cs }
  | .commit a none => some { tag := .commit, inputs := [a] }
  | .alloc a n => some { tag := .alloc, inputs := [a,n] }
  | .dealloc a n => some { tag := .dealloc, inputs := [a,n] }
  | .relinquish => some { tag := .relinquish }
  | .tcLd .s32x32b false ds a 0 0 => some ⟨.tcLd ds.length, [a], [], ds⟩
  | .tcSt .s32x32b false a 0 0 xs => some ⟨.tcSt xs.length, [a], xs, []⟩
  | .tcWait w => some { tag := .tcWait w }
  | .mma .f16 d o a aT b i [] none en => some { tag := .mma o aT, inputs := [d,a,b,i,en] }
  | .setmaxnreg => some { tag := .setmaxnreg }
  | .exit => some { tag := .exit }
  | _ => none

/-- The source premise at an actual step. -/
def Reads {L : Type} (e : Env Nat L) (s : State) (p : Port) (ns : List Nat) : Prop :=
  p.inputs.mapM (s.val e) = some ns ∧ (p.data.mapM (s.val e)).isSome

def request (reduce : Term → Term) (window : Nat) (b : Bank) (p : Port) : Option (List Term) := do
  let vs ← p.inputs.mapM (read reduce window b)
  let _ ← p.data.mapM (read reduce window b)
  vs.mapM id

theorem request_ok {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Bank} {s : State}
    {reduce : Term → Term} {ts : List Term} {p : Port} (hs : Sound ρ reduce) (h : Holds ρ b s)
    (he : request reduce e.window b p = some ts) : Reads e s p (ts.map (Term.eval ρ)) := by
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨xs,hx,ys,hy,hv⟩ := he
  obtain ⟨ns,hn,hf⟩ := h.reads (e := e) hs hx
  obtain ⟨ms,hm,-⟩ := h.reads (e := e) hs hy
  rw [← values_eq hf hv]
  exact ⟨hn, Option.isSome_iff_exists.mpr ⟨ms,hm⟩⟩

def nextPC (length pc : Nat) : Tag → Nat
  | .exit => length
  | _ => pc + 1

/-- A client proves this for its selected symbolic results on every nonfaulting step. -/
def Results (ρ : Valuation) (s s' : State) (ds : List Nat) (vs : List Value) : Prop :=
  ∀ b, Holds ρ b s → Holds ρ (write b ds vs) s'

theorem Results.keep {ρ : Valuation} {s s' : State} (h : s'.regs = s.regs) : Results ρ s s' [] [] :=
  fun _ hb => hb.change h

theorem Results.one {ρ : Valuation} {s s' : State} {d x : Nat} {v : Value}
    (h : s'.regs = (s.set d x).regs) (hv : Fits ρ v x) : Results ρ s s' [d] [v] :=
  fun _ hb => (hb.set hv d).change h

theorem Results.two {ρ : Valuation} {s s' : State} {d x p y : Nat} {v w : Value}
    (h : s'.regs = ((s.set d x).set p y).regs) (hv : Fits ρ v x) (hw : Fits ρ w y) :
    Results ρ s s' [d,p] [v,w] :=
  fun _ hb => ((hb.set hv d).set hw p).change h

theorem Results.any {ρ : Valuation} {s s' : State} {ds : List Nat} {cs : List (Val × Nat)}
    (hc : cs.length = ds.length)
    (h : s'.regs = ((ds.zip cs).foldl (fun t (d,_,n) => t.set d n) s).regs) :
    Results ρ s s' ds (List.replicate ds.length none) := by
  intro b hb
  refine (hb.write ds ?_).change h
  rw [← hc]
  clear hc h
  induction cs with
  | nil => exact .nil
  | cons c cs ih => rw [List.length_cons, List.replicate_succ]; exact .cons (fits_unknown _ _) ih

end Lachesis.Flow
