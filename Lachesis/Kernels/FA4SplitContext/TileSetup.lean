import Kernels.FA4SplitContext.PrepareBarrier
import Kernels.FA4SplitContext.TileRegion
import Proofs.Kit.Warp.Count

/-! # Stream entry and synchronization steps of the forward prologue -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {n m pc : Nat} {r : Regs} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0)

def initFence (pc : Nat) : Entry L :=
  {pc, shape := fun _ out => out = ⟨[[.fence (.restricted .mbarInit)]],[]⟩}

include text in
theorem fence (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.fence (.restricted .mbarInit)))
    (next : Walk e n (pc+1) m r tail) :
    Walk e (n+1) pc m r (initFence pc :: tail) := by
  refine act text hp line (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s out z hs ⟨_,_,h⟩
  cases h
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

def adjust (e : Env Reg L) (pc : Nat) (w : L) : Entry L where
  pc := pc
  shape m out := ∃ (s : State) (u : Told), s.pc = pc ∧ s.meets = m ∧
    (out = ⟨syncEvs e s full 0 false u ++
        [[.acc ⟨[w],.rmw .weak (.wg pc (e.tid%wgThreads) e.wgLanes) none (u.own 2)⟩]],[]⟩ ∨
      (out = StepOut.fail ⟨[[meetEv e s full 0 u.ins]],[]⟩ ∧ MeetOk s u.ins = false))
  reply := heard pc (fun _ => 0)
  meets := 1

include text in
set_option maxHeartbeats 1000000 in
theorem setmax {w : L}
    (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (none,.setmaxnreg)) (word : e.wg = some w)
    (next : Walk e n (pc+1) (m+1) r tail) :
    Walk e (n+1) pc m r (adjust e pc w :: tail) := by
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (d : Pick) :
      Instr.step e s u d .setmaxnreg = meetStep e s .setmaxnreg 0 false u d
        [[.acc ⟨[w],.rmw .weak (.wg pc (e.tid%wgThreads) e.wgLanes) none (u.own 2)⟩]] (some s) := by
    simp only [Instr.step,word,hs.pc,Option.bind_eq_bind,Option.bind_some]
  refine act text hp line (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [meetStep,show (Instr.setmaxnreg (R:=Reg)).mask = some (.imm full) from rfl,
      show s.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
      guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s out z hs ⟨u,d,h⟩
  rw [step s hs] at h
  simp only [meetStep,show (Instr.setmaxnreg (R:=Reg)).mask = some (.imm full) from rfl,
    show s.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
    guard,show full % 2^32 = full from rfl,show full.testBit e.lane = true from allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  have head : (out.own[0]?).bind (·[0]?) = some (meetEv e s full 0 u.ins) := by
    rw [← h.1]
    cases eq : MeetOk s u.ins <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases eq : MeetOk s u.ins
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
  intro reply
  change heard pc (fun _ => 0) out at reply
  have all := reply _ _ u.ins head
  have ready : MeetOk s u.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true]
    intro j _
    simp [all,hs.pc]
  simp only [Bool.and_true,ready,↓reduceIte] at h
  rw [← h.2]
  exact ⟨pc+1,r,⟨hs.next.pc,congrArg (· + 1) hs.mt,hs.kn,trivial⟩,next⟩

def start : Entry L := {pc:=5309, shape := fun _ out => out = ⟨[[.asyncWait .start]],[]⟩}

private noncomputable def lateLine (i : Nat) : Lachesis.Flow.Line :=
  if i < 5309 then forward.line i
  else if i = 5309 then (none,.asyncWait .start) else (none,.bra 0)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem lateText : OfText (S.prog.env t) lateLine 5311 0 := by
  refine ⟨fun {i} hi => ?_,(Tile.text H ht).window⟩
  have bound := Nat.blt_eq.mp hi
  unfold lateLine
  by_cases early : i < 5309
  · rw [ite_eq_left early]
    exact (Tile.text H ht).code (Nat.blt_eq.mpr early)
  · rw [ite_eq_right early,(code H ht).1]
    have len : forward.program.body.length = 5309 := by rw [forward.body]; simp
    rw [List.getElem?_append_right (by omega),len]
    rcases (show i = 5309 ∨ i = 5310 by omega) with rfl|rfl <;> rfl

theorem startAfter {xs : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 0 0 (initial t.2.2.val t.2.1.val c.grid) xs) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+2)
      (S.prog.env t).start (start :: xs) := by
  suffices Walk (S.prog.env t) (n+2) 5309 0 (initial t.2.2.val t.2.1.val c.grid) (start :: xs)
    from this _ (beginAt H ht)
  refine act (lateText H ht) rfl (i:=.asyncWait .start) rfl (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s out z hs ⟨_,_,step⟩
  cases step
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,Go.jump (lateText H ht) rfl rfl next⟩⟩

theorem units :
    (S.prog.env t).peers full = 32 ∧ (S.prog.env t).ctaSize = 512 ∧
    (S.prog.env t).wg = some (some 1,.wg t.2.1.val (t.2.2.val/128)) := by
  have sz : S.launches[t.1].ℓ.nthreads = 512 := by
    rw [KLaunch.nthreads,(geometry H ht).2.1]
    rfl
  have hw := Warp.peers (d:=S.launches[t.1].d)
    (show S.launches[t.1].ℓ.nthreads % 32 = 0 by rw [sz]) t.2
  have eq : (S.prog.env t).wg = some (some t.1.val,.wg t.2.1.val (t.2.2.val/128)) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  rw [ht] at eq
  refine ⟨?_,?_,eq⟩
  · rw [Launches.env_own,Launches.late]
    split <;> exact hw
  · rw [Launches.env_own,Launches.late]
    split <;> change 32 * ((S.launches[t.1].ℓ.nthreads + 31)/32) = 512 <;> rw [sz]

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.startAfter
