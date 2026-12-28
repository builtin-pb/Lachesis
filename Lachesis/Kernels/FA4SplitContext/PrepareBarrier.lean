import Kernels.FA4SplitContext.PrepareShuffle

/-! # The two phases of barrier 0

A successful arrival follows the warp meeting. The attempted meeting
already fixes the offer to zero, before a single response is checked. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat} {pc m n : Nat}
  {b : Regs} {tail : List (Entry L)}

def barrier (e : Env Reg L) (pc : Nat) : Entry L where
  pc := pc
  shape m r := ∃ (s : State) (u : Told), s.pc = pc ∧ s.meets = m ∧
    (r = ⟨syncEvs e s full 0 false u ++ barEvs (e.bar 0) (0,none) 0 e.ctaSize 1 true
      (u.own 2) (u.own 3),[]⟩ ∨ (r = StepOut.fail ⟨[[meetEv e s full 0 u.ins]],[]⟩ ∧
      (MeetOk s u.ins && ArgOk 0 u.ins) = false))
  reply := heard pc (fun _ => 0)
  meets := 1

theorem sync (text : OfText env line N W)
    (peers : env.peers full = 32)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.bar (.imm 0) (.imm 0) .sync))
    (next : Walk env n (pc+1) (m+1) b tail) :
    Walk env (n+1) pc m b (barrier env pc :: tail) := by
  let i : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have wt : weight env = 1 := by unfold weight; rw [peers]; split <;> rfl
  have step (s : State) (u : Told) (d : Pick) :
      Instr.step env s u d i = meetStep env s i 0 false u d
      (barEvs (env.bar 0) (0,none) 0 env.ctaSize 1 true (u.own 2) (u.own 3)) (some s) (ArgOk 0 u.ins) := by
    change ((s.barId env (.imm 0)).bind fun id => (some (0:Nat)).bind fun kk =>
      (env.barCount (kk % 2^32) true).bind fun cnt => _) = _
    rw [wt]
    rfl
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
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv env s full 0 u.ins) := by
    rw [← h.1]
    cases e : MeetOk s u.ins && ArgOk 0 u.ins <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases e : MeetOk s u.ins && ArgOk 0 u.ins
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
  intro reply
  change heard pc (fun _ => 0) r at reply
  have heardAll := reply _ _ u.ins head
  have ready : (MeetOk s u.ins && ArgOk 0 u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    constructor <;> intro j _ <;> simp [heardAll,hs.pc]
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  exact ⟨pc+1,b,⟨hs.next.pc,congrArg (· + 1) hs.mt,hs.kn,trivial⟩,next⟩

end Lachesis.FA4SplitContext.Prepare
