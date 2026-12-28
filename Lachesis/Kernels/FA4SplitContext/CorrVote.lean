import Kernels.FA4SplitContext.PrepareShuffle

/-! # Full-mask ballots over arbitrary predicates -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Lachesis.Flow
variable {L : Type} {e : Env Nat L} {pc n m W : Nat} {r : Regs} {tail : List (Entry L)}
  {body : Nat → Lachesis.Flow.Line} {N : Nat} (text : OfText e body N W)

def votes (pc : Nat) (v : Nat → Nat) := voteOf .ballot (fun j => some ⟨pc,v j⟩)

include text in
set_option maxHeartbeats 1200000 in
theorem vote {x : Nat} {arg : Src Nat} (v : Nat → Nat)
    (hp : Nat.blt pc N = true)
    (line : body pc = (none,.vote .ballot x arg false (.imm full)))
    (val : opd W r arg = some (v e.lane)) (bit : v e.lane = 0 ∨ v e.lane = 1)
    (next : Walk e n (pc+1) (m+1) ((x,votes pc v)::r) tail) :
    Walk e (n+1) pc m r (exchange e pc v :: tail) := by
  let i : Instr Reg := .vote .ballot x arg false (.imm full)
  let after := fun (s : State) (u : Told) => s.set x (voteOf .ballot u.ins)
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (d : Pick) :
      Instr.step e s u d i = meetStep e s i (v e.lane) false u d [] (some (after s u)) := by
    change ((s.val e arg).bind fun _ => _) = _
    rw [hs.kn.opd text val]
    rcases bit with z|z <;> rw [z] <;> rfl
  refine act text hp line (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val e (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit e.lane = true from allLanes _,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s a z hs ⟨u,d,h⟩
  rw [step s hs] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val e (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit e.lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have head : (a.own[0]?).bind (·[0]?) = some (meetEv e s full (v e.lane) u.ins) := by
    rw [← h.1]
    cases eq : MeetOk s u.ins <;> rfl
  constructor
  · refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases eq : MeetOk s u.ins
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inl rfl
  intro reply
  change heard pc v a at reply
  have all := reply _ _ u.ins head
  have ready : MeetOk s u.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true]
    intro j _
    simp [all,hs.pc]
  have vote : u.ins = fun j => some ⟨pc,v j⟩ := funext all
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  refine ⟨pc+1,(x,votes pc v)::r,?_,next⟩
  unfold after
  rw [vote]
  exact ⟨hs.next.pc,congrArg (· + 1) hs.mt,(hs.set _ _).kn,trivial⟩

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.vote
