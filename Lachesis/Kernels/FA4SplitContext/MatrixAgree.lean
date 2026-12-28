import Kernels.FA4SplitContext.CorrBarrier
import Kernels.FA4SplitContext.MatrixLayout

/-! # Full-warp agreement on allocator operands -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

abbrev Stages := State → Told → Pick → Option (List (List (Ev Location)))

def collective (e : Env Reg Location) (pc arg : Nat) (steps : Stages) : Entry Location where
  pc := pc
  shape m r := ∃ (s : State) (u : Told) (d : Pick) (rest : List (List (Ev Location))),
    s.pc = pc ∧ s.meets = m ∧ steps s u d = some rest ∧
    (r = ⟨syncEvs e s full arg false u ++ rest,[]⟩ ∨
      (r = StepOut.fail ⟨[[meetEv e s full arg u.ins]],[]⟩ ∧
        (MeetOk s u.ins && ArgOk arg u.ins) = false))
  reply := heard pc (fun _ => arg)
  meets := 1

variable {env : Env Reg Location} {pc m n : Nat}
  {b : Regs} {tail : List (Entry Location)}

set_option maxHeartbeats 1000000 in
theorem agree (text : OfText env forward.line 5309 0)
    {i : Instr Reg} {arg : Nat} {steps : Stages}
    (hp : Nat.blt pc 5309 = true) (hc : forward.line pc = (none,i))
    (mask : i.mask = some (.imm full))
    (can : ∀ s, ∃ rest, steps s .all .all = some rest)
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u d,
      Instr.step env s u d i = (steps s u d).bind fun rest =>
      meetStep env s i arg false u d rest (some s) (ArgOk arg u.ins))
    (next : Walk env n (pc+1) (m+1) b tail) :
    Walk env (n+1) pc m b (collective env pc arg steps :: tail) := by
  refine act text hp hc (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    obtain ⟨rest,ok⟩ := can s
    rw [step s hs,ok,Option.bind_some]
    simp only [meetStep,mask,
      show s.val env (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
      guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  obtain ⟨rest,valid,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [meetStep,mask,
    show s.val env (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
    guard,show full % 2^32 = full from rfl,show full.testBit env.lane = true from allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv env s full arg u.ins) := by
    rw [← h.1]
    cases e : MeetOk s u.ins && ArgOk arg u.ins <;> rfl
  constructor
  · refine ⟨s,u,d,rest,hs.pc,hs.mt,valid,?_⟩
    rw [← h.1]
    cases e : MeetOk s u.ins && ArgOk arg u.ins
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
  intro reply
  change heard pc (fun _ => arg) r at reply
  have heardAll := reply _ _ u.ins head
  have ready : (MeetOk s u.ins && ArgOk arg u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    constructor <;> intro j _ <;> simp [heardAll,hs.pc]
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  exact ⟨pc+1,b,⟨hs.next.pc,congrArg (· + 1) hs.mt,hs.kn,trivial⟩,next⟩


theorem allocator {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    (H : History c S p f a) (ht : t.1.val = 1) :
    (S.prog.env t).alloc = some (some 1,Loc.alloc t.2.1.val 1) := by
  have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  have unpaired : S.launches[t.1].d.paired = false := by
    rw [Tile.second H ht,Tile.kernel H,W15.unpaired]
  rw [eq]
  change (some (if S.launches[t.1].d.paired = true then
    Loc.alloc (evenCta S.launches[t.1].ℓ.clusters t.2.1.val) 2 else Loc.alloc t.2.1.val 1)).map
      (some t.1.val,·) = _
  rw [if_neg (by rw [unpaired]; decide),Option.map_some]
  exact congrArg (fun j => some (some j,Loc.alloc t.2.1.val 1)) ht

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.agree
