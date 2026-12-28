import Kernels.FA4Backward.Trace
import Kernels.FA4Backward.Vector
import Kernels.AllReduce.Actions

/-! # Rules for recording a step

Retain the vector record, including the values told to the thread. All
elements use the original instruction's width. A later proof can discharge
the fallback alternatives by resolving each read. -/

namespace Lachesis.Backward.Script
open Front Lachesis.Flow
open AllReduce (readVec writeVec)
variable {S : Launches} {t : S.Thread} {A : Type} {p : Script A}
  {K : State → Prop} {b : Regs} {line : Nat → Flow.Line} {N W pc n m : Nat}
  {a : A} {f : List A} {log : List Record}

abbrev Walk (p : Script A) (t : S.Thread) (K : State → Prop) (n pc m : Nat)
    (b : Regs) (f : List A) (log : List Record) :=
  Go (S.prog.env t) (fun _ _ => True) (p.plan t) K n pc m b (f,log)

theorem record (tx : OfText (S.prog.env t) line N W) {i : Instr Reg}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,i))
    (can : ∀ s, At K s pc m b → Can (S.prog.env t) s i)
    (did : ∀ s r z, At K s pc m b → Took (S.prog.env t) s i r z →
      p.shape a m r ∧ (p.reply a m r → r.fails = false ∧
        ∃ b' K', At K' z (pc+1) (m+p.meetings a) b' ∧
          p.Walk t K' n (pc+1) (m+p.meetings a) b' f (r::log))) :
    p.Walk t K (n+1) pc m b (a::f) log := by
  refine Go.step tx hp hc can ?_
  intro s r z hs hh _
  obtain ⟨shape,go⟩ := did s r z hs hh
  by_cases yes : p.reply a m r
  · obtain ⟨ok,b',K',hz,cont⟩ := go yes
    rw [hz.mt]
    exact .inl ⟨some a,(f,r::log),_,_,_,⟨rfl,rfl,rfl,shape,yes,ok⟩,hz,cont⟩
  exact .inr ⟨some a,⟨f,rfl⟩,shape,yes⟩

theorem simple (tx : OfText (S.prog.env t) line N W) {i : Instr Reg} {r : Record}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,i))
    (eq : ∀ s, At K s pc m b → ∀ u v, Instr.step (S.prog.env t) s u v i = some (r,s.adv))
    (meet : p.meetings a = 0) (shape : p.shape a m r) (ok : r.fails = false)
    (cont : p.Walk t K n (pc+1) m b f (r::log)) :
    p.Walk t K (n+1) pc m b (a::f) log := by
  refine record tx hp hc (fun s hs => ⟨.all,.all,_,_,eq s hs _ _⟩) ?_
  rintro s r' z hs ⟨u,v,step⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((eq s hs u v).symm.trans step))
  rw [meet]
  exact ⟨shape,fun _ => ⟨ok,_,_,hs.next,cont⟩⟩

variable {sp : Win} {w addr : Nat} {ls : List (List Place)} {src : Src Reg}

theorem store (tx : OfText (S.prog.env t) line N W) {as : List (Src Reg)} {xs : List Nat}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.st .weak sp w src as))
    (ha : opd W b src = some addr) (hv : vals W b as = some xs)
    (mem : (S.prog.env t).elems sp w as.length addr = some ls)
    (meet : p.meetings a = 0) (shape : p.shape a m (writeVec ls .weak w xs))
    (cont : p.Walk t K n (pc+1) m b f (writeVec ls .weak w xs :: log)) :
    p.Walk t K (n+1) pc m b (a::f) log := by
  refine simple tx hp hc ?_ meet shape ?_ cont
  · intro s hs u v
    simp only [Instr.step,hs.kn.opd tx ha,hs.kn.opds tx hv,Option.bind_eq_bind,
      Option.bind_some,mem]; rfl
  simp [StepOut.fails,writeVec]

def loaded (b : Regs) (w : Nat) (ds : List Reg) (u : Told) (v : Pick) : Regs :=
  ds.zipIdx.foldl (fun b (d,j) => (d,(u.own j).loaded w (v.num j)) :: b) b

private theorem assigned (u : Told) (v : Pick) (w : Nat) (ds : List (Reg × Nat))
    {s : State} (h : At K s pc m b) :
    At K (ds.foldl (fun z (d,j) => z.set d ((u.own j).loaded w (v.num j))) s) pc m
      (ds.foldl (fun b (d,j) => (d,(u.own j).loaded w (v.num j)) :: b) b) := by
  induction ds generalizing s b with
  | nil => exact h
  | cons d ds ih => exact ih (h.set _ _)

theorem load (tx : OfText (S.prog.env t) line N W) {ds : List Reg}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak sp w ds src))
    (ha : opd W b src = some addr) (mem : (S.prog.env t).elems sp w ds.length addr = some ls)
    (meet : p.meetings a = 0) (shape : ∀ u, p.shape a m (readVec ls .weak u))
    (cont : ∀ u v, p.reply a m (readVec ls .weak u) →
      p.Walk t K n (pc+1) m (loaded b w ds u v) f (readVec ls .weak u :: log)) :
    p.Walk t K (n+1) pc m b (a::f) log := by
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.ld .weak sp w ds src) =
        some (readVec ls .weak u,
          (ds.zipIdx.foldl (fun z (d,j) => z.set d ((u.own j).loaded w (v.num j))) s).adv) := by
    simp only [Instr.step,loadStep,hs.kn.opd tx ha,Option.bind_eq_bind,Option.bind_some,mem]; rfl
  refine record tx hp hc (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans h))
  rw [meet]
  refine ⟨shape u,fun yes => ⟨?_,_,_,(assigned u v w ds.zipIdx hs).next,cont u v yes⟩⟩
  simp [StepOut.fails,readVec]

def exitRecord : Record := ⟨[[.exit]],[]⟩

theorem exit (tx : OfText (S.prog.env t) line N W)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.exit))
    (meet : p.meetings a = 0) (shape : p.shape a m exitRecord) (ok : p.reply a m exitRecord)
    (finish : p.finish (exitRecord :: log)) :
    p.Walk t K 2 pc m b [a] log := by
  refine Go.step tx hp hc (fun s _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨u,v,h⟩ _
  change some (exitRecord,{ s with pc := (S.prog.env t).code.length }) = some (r,z) at h
  cases h
  refine .inl ⟨some a,([],exitRecord::log),(S.prog.env t).code.length,[],fun _ => True,?_,?_,?_⟩
  · exact ⟨rfl,rfl,by rw [meet]; exact hs.mt,shape,ok,rfl⟩
  · exact ⟨rfl,rfl,by simp [Knows],trivial⟩
  intro s' hs'
  have done : Exited (S.prog.env t) s' := List.getElem?_eq_none (le_of_eq hs'.pc.symm)
  exact .inl ⟨⟨done,rfl,finish⟩,Flow.Exited.stuck done⟩

end Lachesis.Backward.Script
#print axioms Lachesis.Backward.Script.load
#print axioms Lachesis.Backward.Script.store
#print axioms Lachesis.Backward.Script.exit
