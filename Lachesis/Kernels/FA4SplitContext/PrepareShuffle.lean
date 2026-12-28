import Kernels.FA4SplitContext.PreparePlan

/-! # The full-mask shuffle used at nine sites of prepare

The trace specifies every offer at that meeting. If an attempted
shuffle fails, even its first stage has the offer from the actual
operand. A matching response determines the selected register. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat} {pc m n : Nat}
  {b : Regs} {tail : List (Entry L)}

def heard (pc : Nat) (values : Nat → Nat) (r : StepOut L) : Prop :=
  ∀ l o ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) →
    ∀ j : Fin 32, ins j = some ⟨pc,values j⟩

def offered (e : Env Reg L) (pc x : Nat) (values : Nat → Nat) : Entry L where
  pc := pc
  shape m r := ∃ (s : State) (u : Told), s.pc = pc ∧ s.meets = m ∧
    let ok : StepOut L := ⟨syncEvs e s full x false u,[]⟩
    r = ok ∨ (r = ok.fail ∧ ∃ j, u.ins j = none) ∨
      (r = StepOut.fail ⟨[[meetEv e s full x u.ins]],[]⟩ ∧ MeetOk s u.ins = false)
  reply := heard pc values
  meets := 1

def exchange (e : Env Reg L) (pc : Nat) (values : Nat → Nat) : Entry L :=
  offered e pc (values e.lane) values

theorem allLanes (i : Fin 32) : (full % 2^32).testBit i = true := by
  revert i
  decide +kernel

private theorem agree {s : State} {u : Told} {values : Nat → Nat} (hs : s.pc = pc)
    (h : ∀ j : Fin 32, u.ins j = some ⟨pc,values j⟩) :
    MeetOk s u.ins = true := by
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro j _
  simp [h,hs]

set_option maxHeartbeats 1200000 in
theorem shuffleOffered (text : OfText env line N W)
    {mode : ShflMode} {x p k val : Nat} {src arg clamp : Src Reg} {cut : Nat} (values : Nat → Nat)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.shfl mode x p src arg clamp (.imm full)))
    (operand : opd W b src = some val) (off : opd W b arg = some k)
    (limit : opd W b clamp = some cut)
    {j : Nat} {inRange : Bool} (source : shflSrc mode env.lane k cut = (j,inRange)) (bound : j < 32)
    (next : Walk env n (pc+1) (m+1) ((p,if inRange then 1 else 0)::(x,values j)::b) tail) :
    Walk env (n+1) pc m b (offered env pc (val % 2^32) values :: tail) := by
  let i : Instr Reg := .shfl mode x p src arg clamp (.imm full)
  let idx : Fin 32 := ⟨j,bound⟩
  let after := fun (s : State) (u : Told) => (u.ins idx).map fun o =>
    (s.set x o.arg).set p (if inRange then 1 else 0)
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u : Told) (d : Pick) :
      Instr.step env s u d i = meetStep env s i (val % 2^32) false u d [] (after s u) := by
    change ((s.val env src).bind fun _ => _) = _
    simp only [hs.kn.opd text operand,Option.bind_some,hs.kn.opd text off,
      hs.kn.opd text limit,Option.bind_eq_bind,source,Nat.mod_eq_of_lt bound]
    rfl
  refine act text hp hc (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) =
      some (meetEv env s full (val % 2^32) u.ins) := by
    rw [← h.1]
    cases e : MeetOk s u.ins <;> cases hu : after s u <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases e : MeetOk s u.ins
    · exact .inr (.inr ⟨rfl,rfl⟩)
    cases hu : after s u
    · refine .inr (.inl ⟨rfl,idx,?_⟩)
      cases hx : u.ins idx
      · rfl
      simp [after,hx] at hu
    · exact .inl rfl
  intro reply
  change heard pc values r at reply
  have heardAll := reply _ _ u.ins head
  have ready := agree hs.pc heardAll
  have success : after s u = some ((s.set x (values j)).set p (if inRange then 1 else 0)) := by
    simp [after,heardAll,idx]
  rw [ready,if_pos rfl,success] at h
  rw [← h.2]
  refine ⟨pc+1,(p,if inRange then 1 else 0)::(x,values j)::b,?_,next⟩
  exact ⟨hs.next.pc,congrArg (· + 1) hs.mt,((hs.set _ _).set _ _).kn,trivial⟩

theorem shuffleVia (text : OfText env line N W)
    {mode : ShflMode} {x p k val : Nat} {src arg clamp : Src Reg} {cut : Nat} (values : Nat → Nat)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.shfl mode x p src arg clamp (.imm full)))
    (operand : opd W b src = some val) (off : opd W b arg = some k)
    (limit : opd W b clamp = some cut) (offer : val % 2^32 = values env.lane)
    {j : Nat} {inRange : Bool} (source : shflSrc mode env.lane k cut = (j,inRange)) (bound : j < 32)
    (next : Walk env n (pc+1) (m+1) ((p,if inRange then 1 else 0)::(x,values j)::b) tail) :
    Walk env (n+1) pc m b (exchange env pc values :: tail) := by
  have h := shuffleOffered text values hp hc operand off limit source bound next
  rw [offer] at h
  exact h

theorem shuffle (text : OfText env line N W)
    {mode : ShflMode} {x p k val : Nat} {src : Src Reg} (values : Nat → Nat)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.shfl mode x p src (.imm k) (.imm 31) (.imm full)))
    (operand : opd W b src = some val) (offer : val % 2^32 = values env.lane)
    {j : Nat} {inRange : Bool} (source : shflSrc mode env.lane k 31 = (j,inRange)) (bound : j < 32)
    (next : Walk env n (pc+1) (m+1) ((p,if inRange then 1 else 0)::(x,values j)::b) tail) :
    Walk env (n+1) pc m b (exchange env pc values :: tail) := by
  exact shuffleVia (k:=k) (cut:=31) text values hp hc operand rfl rfl offer source bound next

end Lachesis.FA4SplitContext.Prepare
