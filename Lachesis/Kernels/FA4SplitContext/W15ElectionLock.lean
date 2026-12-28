import Kernels.FA4SplitContext.W15ElectionTable
import Kernels.FA4SplitContext.W15ElectionLeave

/-! # Closing the intervals of lane-dependent work -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i i' j j' pc d : Nat} {o o' : Offer}
  {s z s' z' : State} {r : Record}

def same (s s' : State) (d : Nat) := ∃ v, s.regs d = some v ∧ s'.regs d = some v

structure Lane (H : History c S p f a) (t : S.Thread) (m i : Nat) (o : Offer)
    (j : Nat) (s : State) : Prop extends Journey H t m i o j s where
  low : 370 ≤ s.pc
  high : s.pc < 742
  warp : s.regs 43 = some 15

structure Paired (H : History c S p f a) (t u : S.Thread) (m i i' : Nat) (o o' : Offer)
    (j j' : Nat) (s s' : State) : Prop where
  left : Lane H t m i o j s
  right : Lane H u m i' o' j' s'
  cta : t.2.1.val = u.2.1.val
  pc : s.pc = s'.pc
  num : s.meets = s'.meets
  bankEq : ∀ d ∈ bank s.pc, same s s' d

theorem Paired.get (P : Paired H t u m i i' o o' j j' s s') {src : Src Reg}
    (hd : known (bank s.pc) src) :
    ∃ v, s.val (S.prog.env t) src = some v ∧ s'.val (S.prog.env u) src = some v := by
  cases src with
  | imm v => exact ⟨v,rfl,rfl⟩
  | reg d => exact P.bankEq d (List.contains_iff_mem.mp hd)
  | _ => contradiction

variable (P : Lane H t m i o j s)
include P

theorem Lane.valid : check s.pc (Tile.lineAt s.pc) := good P.low P.high

theorem Lane.stays (step : Next (S.prog.env t) s r z) : z.regs 43 = some 15 := by
  refine ((Tile.decoded_step H P.ht step).2.2.2 _ ?_).trans P.warp
  intro h
  have hn := (Bool.and_eq_true_iff.mp P.valid).1
  simp [List.contains_iff_mem.mpr h] at hn
  exact hn h

theorem Lane.sealed (step : Next (S.prog.env t) s r z)
    (rest : Journey H t m i o (j+1) z) : z.pc ≠ 742 ∧ z.pc ≠ 5311 :=
  ⟨fun pc => Enter.drain rest pc (P.stays step),rest.bound.ne⟩

omit P in
theorem Lane.joined {j : Nat} {s : State} (P : Lane H t m i o j s) :
    ∃ l y, Lane H t m i o l y ∧ j ≤ l ∧ (joinAt s.pc ≠ s.pc → j < l) ∧
      y.pc = joinAt s.pc ∧ y.meets=s.meets ∧ ∀ d ∈ bank s.pc, y.regs d=s.regs d := by
  by_cases eq : joinAt s.pc = s.pc
  · exact ⟨j,s,P,le_rfl,fun h => (h eq).elim,eq.symm,rfl,fun _ _ => rfl⟩
  have ok := (Bool.and_eq_true_iff.mp P.valid).2
  rw [if_neg (mt Nat.beq_eq.mp eq)] at ok
  obtain ⟨silent,all⟩ := Bool.and_eq_true_iff.mp ok
  have clear : (Tile.lineAt s.pc).2.mask.isSome = false := by simpa using silent
  obtain ⟨r,z,_,h,⟨_,bad,_⟩|rest⟩ := P.one
  · exact Bool.noConfusion (clear.symm.trans bad)
  obtain ⟨_,_,mem,keep⟩ := Tile.decoded_step H P.ht h
  have good := List.all_eq_true.mp all z.pc mem
  have cut := P.sealed h rest
  simp only [apart,Bool.or_eq_true,Nat.beq_eq,cut.2,false_or,Bool.and_eq_true,
    Nat.ble_eq,Nat.blt_eq,beq_iff_eq] at good
  obtain ⟨⟨⟨⟨lo,hi⟩,jump⟩,banks⟩,dst⟩ := good
  have Q : Lane H t m i o (j+1) z := ⟨rest,lo,hi,P.stays h⟩
  have no : ¬∃ l o ins, Warp.MeetR r l o ins := by
    rintro ⟨_,_,_,hx⟩
    exact Bool.noConfusion (clear.symm.trans (met H P.ht h hx).1)
  obtain ⟨l,y,next,ge,_,pc,num,reg⟩ := Lane.joined Q
  refine ⟨l,y,next,Nat.le_of_succ_le ge,fun _ => ge,pc.trans jump,?_,?_⟩
  · rw [num,(Warp.next_meets h).1,if_neg no,Nat.add_zero]
  intro d hd
  have hz : d ∈ bank z.pc := banks.symm ▸ hd
  rw [reg d hz,keep d]
  intro mem
  have n := List.all_eq_true.mp dst _ hz
  simp [List.contains_iff_mem.mpr mem] at n
  exact n mem
termination_by i-j
decreasing_by have := rest.le; omega

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Lane.joined
