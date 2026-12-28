import Kernels.FA4SplitContext.PrepareCount
import Proofs.Kit.StepFacts

/-! # The scheduler's observable steps

The trace retains the PC and every event of each instruction with an
effect. Following an arbitrary issued prefix can stop at a load or
meeting. Its record is still constrained at the stopping point. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

structure Entry (L : Type) where
  pc : Nat
  shape : Nat → StepOut L → Prop
  reply : StepOut L → Prop := fun _ => True
  meets : Nat := 0

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat} {pc m n : Nat}
  {b : Regs} {tail : List (Entry L)}

def script (e : Env Reg L) : Plan L (List (Entry L)) (Option (Entry L)) where
  does m es r tag m' es' := match tag with
    | none => es = es' ∧ r = ⟨[],[]⟩ ∧ m' = m
    | some x => es = x :: es' ∧ x.shape m r ∧ x.reply r ∧ m' = m + x.meets
  ends es s := es = [] ∧ Exited e s
  stops m es r tag := ∃ x rest, es = x :: rest ∧ tag = some x ∧ x.shape m r ∧ ¬ x.reply r
  idle := none
  idles _ _ := ⟨rfl,rfl,rfl⟩

abbrev Walk (e : Env Reg L) := Flow.Go e (fun _ _ => True) (script e) (fun _ => True)

theorem act (text : OfText env line N W)
    {i : Instr Reg} {x : Entry L} (hp : Nat.blt pc N = true) (hc : line pc = (none,i))
    (can : ∀ s, At (fun _ => True) s pc m b → Can env s i)
    (did : ∀ s r z, At (fun _ => True) s pc m b → Took env s i r z →
      x.shape m r ∧ (x.reply r → ∃ pc' b', At (fun _ => True) z pc' (m + x.meets) b' ∧
        Walk env n pc' (m + x.meets) b' tail)) :
    Walk env (n+1) pc m b (x :: tail) := by
  refine Go.step text hp hc can fun s r z hs ht _ => ?_
  obtain ⟨shape,k⟩ := did s r z hs ht
  by_cases ans : x.reply r
  · obtain ⟨pc',b',hz,cont⟩ := k ans
    rw [hz.mt]
    exact .inl ⟨some x, tail, pc', b', (fun _ => True), ⟨rfl,shape,ans,rfl⟩, hz,cont⟩
  exact .inr ⟨some x,x,tail,rfl,rfl,shape,ans⟩

def write (pc : Nat) (bytes : List L) (v : Nat) : Entry L :=
  {pc, shape := fun _ r => r = ⟨[[.acc ⟨bytes,.write .weak (v % 2^32)⟩]],[]⟩}

theorem put (text : OfText env line N W)
    {sp : Win} {dst src : Src Reg} {a v : Nat} {bytes : List L}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.st .weak sp 4 dst [src]))
    (addr : opd W b dst = some a) (val : vals W b [src] = some [v])
    (mem : env.bytes sp 4 4 a = some bytes)
    (next : Walk env n (pc+1) m b tail) : Walk env (n+1) pc m b (write pc bytes v :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step env s u d (.st .weak sp 4 dst [src]) =
        some (⟨[[.acc ⟨bytes,.write .weak (v % 2^32)⟩]],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd text addr,hs.kn.opds text val,List.length_singleton,
      Env.elems_one,mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

def last : Entry L :=
  {pc := 116, shape := fun _ r => r = ⟨[[.exit]],[]⟩}

theorem finish (text : OfText env scheduler.line 117 0) :
    Walk env (n+2) 116 m b [last] := by
  refine act text rfl (i:=.exit) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨_,_,h⟩
  cases h
  refine ⟨rfl,fun _ => ⟨env.code.length,[],⟨rfl,hs.mt,nofun,trivial⟩,?_⟩⟩
  intro t ht
  have done : Exited env t := by simp [Exited,ht.pc]
  exact .inl ⟨⟨rfl,done⟩,Exited.stuck done⟩

end Lachesis.FA4SplitContext.Prepare
