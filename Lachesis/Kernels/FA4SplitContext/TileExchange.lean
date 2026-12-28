import Kernels.FA4SplitContext.PrepareShuffle
import Kernels.FA4SplitContext.TileEnd

/-! # Full-mask shuffles and ballot of the prefix ends -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Nat L} {pc n m W : Nat} {r : Regs} {tail : List (Entry L)}
  {body : Nat → Lachesis.Flow.Line} {N : Nat} (text : OfText e body N W)

private theorem idx_source (i : Fin 32) : ∀ j < 32, shflSrc .idx i j 31 = (j,true) := by
  revert i
  decide +kernel

include text in
theorem gather {x p j : Nat} {src arg : Src Nat} (v : Nat → Nat)
    (hp : Nat.blt pc N = true)
    (line : body pc = (none,.shfl .idx x p src arg (.imm 31) (.imm full)))
    (val : opd W r src = some (v e.lane)) (offset : opd W r arg = some j)
    (fits : v e.lane < 2^32) (limit : j < 32)
    (next : Walk e n (pc+1) (m+1) ((p,1)::(x,v j)::r) tail) :
    Walk e (n+1) pc m r (exchange e pc v :: tail) :=
  shuffleVia text v hp line val offset rfl (Nat.mod_eq_of_lt fits)
    (idx_source e.lane j limit) limit next

def fromLeft (k i : Nat) := if i < k then i else i-k

private theorem up_source {k i : Nat} (hk : k < 32) (hi : i < 32) :
    shflSrc .up i k 0 = (fromLeft k i,decide (k ≤ i)) ∧ fromLeft k i < 32 := by
  simp only [shflSrc,Nat.mod_eq_of_lt hk,show 0/256%32 = 0 from rfl,Nat.and_zero,
    show 0%32 = 0 from rfl,Nat.zero_or,Nat.zero_and,Nat.zero_add,decide_eq_true_eq,fromLeft]
  by_cases h : k ≤ i
  · simp only [h,if_true,not_lt_of_ge h,if_false,decide_true]; exact ⟨trivial,by omega⟩
  · simp only [h,if_false,lt_of_not_ge h,if_true,decide_false]; exact ⟨trivial,hi⟩

include text in
theorem left {x p k : Nat} {src : Src Nat} (v : Nat → Nat)
    (hp : Nat.blt pc N = true)
    (line : body pc = (none,.shfl .up x p src (.imm k) (.imm 0) (.imm full)))
    (val : opd W r src = some (v e.lane)) (fits : v e.lane < 2^32) (hk : k < 32)
    (next : Walk e n (pc+1) (m+1)
      ((p,if decide (k ≤ e.lane.val) then 1 else 0)::(x,v (fromLeft k e.lane))::r) tail) :
    Walk e (n+1) pc m r (exchange e pc v :: tail) :=
  shuffleVia text v hp line val rfl rfl (Nat.mod_eq_of_lt (by omega))
    (up_source hk e.lane.isLt).1 (up_source hk e.lane.isLt).2 next

theorem add_first {v : Nat → Nat} {i : Nat} (hi : i < 32) (small : up 1 v i < 2^32) :
    let eq := AluOp.apply (.setp .eq 32 false) [i,0]
    let x := AluOp.apply .selp [0,v (fromLeft 1 i),eq]
    AluOp.apply (.add 32) [x,v i] = up 1 v i := by
  try dsimp only
  rw [a_sel,a_eq,a_add]
  unfold up fromLeft
  unfold up at small
  by_cases h : i = 0
  · subst i
    rw [ind_one rfl,if_neg (by decide : ¬(1:Nat) = 0)]
    simp only [ite_eq_left (by decide : 0 < (1:Nat))] at small ⊢
    omega
  · rw [ind_zero (by omega),if_pos rfl,if_neg (by omega : ¬i < 1)]
    simp only [ite_eq_right (by omega : ¬i < 1)] at small ⊢
    omega

theorem add_left {v : Nat → Nat} {i k : Nat} (hi : i < 32) (hk : 0 < k) (hk' : k < 32)
    (small : up k v i < 2^32) :
    let gt := AluOp.apply (.setp .gt 32 false) [i,k-1]
    let x := AluOp.apply .selp [v (fromLeft k i),0,gt]
    AluOp.apply (.add 32) [v i,x] = up k v i := by
  try dsimp only
  rw [a_sel,a_gtu,a_add]
  unfold up fromLeft
  unfold up at small
  by_cases h : i < k
  · rw [ind_zero (by omega),if_pos rfl,if_pos h]
    rw [if_pos h] at small
    omega
  · rw [ind_one (by omega),if_neg (by decide : ¬(1:Nat) = 0),if_neg h]
    simp only [ite_eq_right h] at small ⊢
    omega

set_option maxHeartbeats 1200000 in
include text in
/-- Every lane whose request ends at or before x contributes a one.
If an exchange cannot finish the offer is still constrained. -/
theorem ballot {x b : Nat} {arg : Src Nat} (hb : b ≤ 4)
    (hp : Nat.blt pc N = true)
    (line : body pc = (none,.vote .ballot x arg false (.imm full)))
    (val : opd W r arg = some (ind (e.lane.val < b)))
    (next : Walk e n (pc+1) (m+1) ((x,2^b-1)::r) tail) :
    Walk e (n+1) pc m r (exchange e pc (fun i => ind (i < b)) :: tail) := by
  let i : Instr Reg := .vote .ballot x arg false (.imm full)
  let v := fun j : Nat => ind (j < b)
  let after := fun (s : State) (u : Told) => s.set x (voteOf .ballot u.ins)
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (d : Pick) :
      Instr.step e s u d i = meetStep e s i (v e.lane) false u d [] (some (after s u)) := by
    change ((s.val e arg).bind fun _ => _) = _
    rw [hs.kn.opd text val]
    unfold v
    unfold ind
    split <;> rfl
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
  have vote := vote_popc (ins := u.ins) hb (by intro j; simp [all,v])
  rw [ready,if_pos rfl] at h
  rw [← h.2]
  refine ⟨pc+1,(x,2^b-1)::r,?_,next⟩
  unfold after
  rw [vote.1]
  exact ⟨hs.next.pc,congrArg (· + 1) hs.mt,(hs.set _ _).kn,trivial⟩

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.ballot
