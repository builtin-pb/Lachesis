import Kernels.FA4SplitContext.PrepareShuffle
import Proofs.Kit.Step

/-! # Tensor Memory issues in an observable walk

The load or store starts a unit *before* the meeting. Its record
retains that unit even at a refusal. The full-warp response checks
both the site and the Tensor Memory address. -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat}
  {pc m n : Nat} {b : Regs} {tail : List (Entry L)}

def tensor (e : Env Reg L) (pc a : Nat) (kind : AsyncOp) (ops : Told → List (Access L Nat .unit))
    (check : List (Access L Nat .unit) → Prop) : Entry L where
  pc := pc
  shape m r := ∃ (s : State) (u : Told), s.pc = pc ∧ s.meets = m ∧
    (r = ⟨[.issue kind] :: syncEvs e s full a false u,[ops u]⟩ ∨
      (r = ⟨[[.issue kind],[meetEv e s full a u.ins],[.fail]],[ops u]⟩ ∧
       (MeetOk s u.ins && ArgOk a u.ins) = false))
  reply r :=
    (∀ l o ins, (r.own[1]?).bind (·[0]?) = some (.meet l o ins) →
      ∀ j : Fin 32, ins j = some ⟨pc,a⟩) ∧
    ∀ us ∈ r.unit, check us
  meets := 1

theorem tensorStep (text : OfText env line N W) {i : Instr Reg}
    {a : Nat} {kind : AsyncOp} {ops : Told → List (Access L Nat .unit)}
    {check : List (Access L Nat .unit) → Prop} {dest : Regs} {result : State → Told → Pick → State}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,i)) (mask : i.mask = some (.imm full))
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u d,
      Instr.step env s u d i = tcIssue env s i a u d kind (ops u) (result s u d))
    (done : ∀ s, At (fun _ => True) s pc m b → ∀ u d, check (ops u) →
      At (fun _ => True) (result s u d) pc m dest)
    (next : Walk env n (pc+1) (m+1) dest tail) :
    Walk env (n+1) pc m b (tensor env pc a kind ops check :: tail) := by
  refine act text hp hc (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [tcIssue,meetStep,mask,show s.val env (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  have hm : i.maskAt env s = full := by rw [Instr.maskAt,mask]; rfl
  rcases tcIssue_cases h with ⟨ok,rec_,after⟩|⟨ok,rec_,after⟩
  · rw [hm] at rec_
    refine ⟨⟨s,u,hs.pc,hs.mt,.inl rec_⟩,fun reply => ?_⟩
    have w := done s hs u d (reply.2 (ops u) (by rw [rec_]; simp))
    rw [after]
    exact ⟨pc+1,dest,⟨w.next.pc,congrArg (· + 1) hs.mt,w.kn,trivial⟩,next⟩
  rw [hm] at rec_
  refine ⟨⟨s,u,hs.pc,hs.mt,.inr ⟨rec_,ok⟩⟩,fun reply => ?_⟩
  have heardAll := reply.1 _ _ u.ins (by rw [rec_]; rfl)
  have ready : (MeetOk s u.ins && ArgOk a u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    constructor <;> intro j _ <;> simp [heardAll,hs.pc]
  exact False.elim (by cases ready.symm.trans ok)

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.tensorStep
