import Kernels.FA4SplitContext.PrepareBarrier

/-! # Counted CTA barriers
The count is explicit. Even an arrive without a phase wait has a
warp meeting, at which all lanes have to agree on the same id. -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat} {pc m n : Nat}
  {b : Regs} {tail : List (Entry L)}

def named (e : Env Reg L) (pc : Nat) (id : BarId) (count : Nat) (wait : Bool) : Entry L where
  pc := pc
  shape m r := ∃ (s : State) (u : Told), s.pc = pc ∧ s.meets = m ∧
    (r = ⟨syncEvs e s full id.val false u ++
      barEvs (e.bar id) (count,none) 0 count 1 wait (u.own 2) (u.own 3),[]⟩ ∨
      (r = StepOut.fail ⟨[[meetEv e s full id.val u.ins]],[]⟩ ∧
        (MeetOk s u.ins && ArgOk id.val u.ins) = false))
  reply := heard pc (fun _ => id.val)
  meets := 1

set_option maxHeartbeats 1000000 in
theorem syncNamed (text : OfText env line N W)
    (peers : env.peers full = 32) (id : BarId) (count : Nat) (wait : Bool)
    {key : Src Reg}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.bar key (.imm count) (if wait then .sync else .arrive)))
    (value : opd W b key = some id.val)
    (ok : count < 2^32 ∧ count ≠ 0 ∧ count % 32 = 0)
    (next : Walk env n (pc+1) (m+1) b tail) :
    Walk env (n+1) pc m b (named env pc id count wait :: tail) := by
  let i : Instr Reg := .bar key (.imm count) (if wait then .sync else .arrive)
  have wt : weight env = 1 := by unfold weight; rw [peers]; split <;> rfl
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step env s u d i = meetStep env s i id.val false u d
      (barEvs (env.bar id) (count,none) 0 count 1 wait (u.own 2) (u.own 3))
      (some s) (ArgOk id.val u.ins) := by
    have arg : s.barId env key = some id := by
      simp only [TState.barId,hs.kn.opd text value,Option.bind_eq_bind,Option.bind_some,
        Nat.mod_eq_of_lt (id.isLt.trans (by decide : 16 < 2^32)),dif_pos id.isLt]
    change ((s.barId env key).bind fun _ => (some count).bind fun _ => _) = _
    rw [arg,Option.bind_some,Option.bind_some,Nat.mod_eq_of_lt ok.1,wt]
    cases wait <;> simp only [Env.barCount,ok.2.1,ok.2.2,↓reduceIte,Option.bind_some] <;> rfl
  refine act text hp hc (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,
      show s.val env (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
      guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,
    show s.val env (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
    guard,show full % 2^32 = full from rfl,show full.testBit env.lane = true from allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv env s full id.val u.ins) := by
    rw [← h.1]
    cases e : MeetOk s u.ins && ArgOk id.val u.ins <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases e : MeetOk s u.ins && ArgOk id.val u.ins
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
  intro reply
  change heard pc (fun _ => id.val) r at reply
  have heardAll := reply _ _ u.ins head
  have ready : (MeetOk s u.ins && ArgOk id.val u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    constructor <;> intro j _ <;> simp [heardAll,hs.pc]
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  exact ⟨pc+1,b,⟨hs.next.pc,congrArg (· + 1) hs.mt,hs.kn,trivial⟩,next⟩

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.syncNamed
