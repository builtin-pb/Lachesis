import Kernels.FA4SplitContext.PrepareShuffle

/-! # Warp barriers and ordinary fences in the forward paths -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat} {pc m n : Nat}
  {b : Regs} {tail : List (Entry L)}

def warpSync (e : Env Reg L) (pc : Nat) : Entry L where
  pc := pc
  shape m r := ∃ (s : State) (u : Told), s.pc = pc ∧ s.meets = m ∧
    (r = ⟨syncEvs e s full 0 true u,[]⟩ ∨ (r = StepOut.fail ⟨[[meetEv e s full 0 u.ins]],[]⟩ ∧
      (MeetOk s u.ins) = false))
  reply := heard pc (fun _ => 0)
  meets := 1

theorem warp_bar (text : OfText env line N W)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.barWarp (.imm full)))
    (next : Walk env n (pc+1) (m+1) b tail) :
    Walk env (n+1) pc m b (warpSync env pc :: tail) := by
  let i : Instr Reg := .barWarp (.imm full)
  have step (s : State) (u : Told) (d : Pick) :
      Instr.step env s u d i = meetStep env s i 0 true u d [] (some s) := by rfl
  refine act text hp hc (fun s _ => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,
      show s.val env (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
      guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,
    show s.val env (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
    guard,show full % 2^32 = full from rfl,show full.testBit env.lane = true from allLanes _,
    ↓reduceIte,Bool.and_true,List.append_nil,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv env s full 0 u.ins) := by
    rw [← h.1]
    cases e : MeetOk s u.ins <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases e : MeetOk s u.ins
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
  intro reply
  change heard pc (fun _ => 0) r at reply
  have heardAll := reply _ _ u.ins head
  have ready : (MeetOk s u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    intro j _; simp [heardAll,hs.pc]
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  exact ⟨pc+1,b,⟨hs.next.pc,congrArg (· + 1) hs.mt,hs.kn,trivial⟩,next⟩

def fenceAt (pc : Nat) (f : Fence) : Entry L :=
  {pc, shape := fun _ out => out = ⟨[[.fence f]],[]⟩}

theorem plain_fence (text : OfText env line N W) {f : Fence}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.fence f))
    (next : Walk env n (pc+1) m b tail) :
    Walk env (n+1) pc m b (fenceAt pc f :: tail) := by
  refine act text hp hc (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s out z hs ⟨_,_,h⟩
  cases h
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

#print axioms warp_bar
end Lachesis.FA4SplitContext.Tile
