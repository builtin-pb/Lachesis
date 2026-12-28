import Kernels.FA4SplitContext.MatrixStride
import Kernels.FA4SplitContext.MatrixFollow

/-! # The certified path from a lane load to the corresponding wait -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem stride (k : Equipped t s)
    (step : Next (S.prog.env t) s r z)
    (onPath : OnPath s) (ns : ¬stop (lineAt s.pc))
    (hi : z.pc < 5309) :
    z.pc = s.pc+1 ∧ (4046 ≤ z.pc → OpenGate z) := by
  have ⟨_,_,edge,frame⟩ := decoded_step H ht step
  have ok := moving onPath.1 ns
  simp only [nextSite,Bool.and_eq_true] at ok
  have jump := ok.1.1.1.2
  by_cases late : 4046 ≤ s.pc
  · have h := List.all_eq_true.mp guards_ok _ (List.mem_range.mpr (hot_bound onPath.1))
    have off : Nat.blt s.pc 4046 = false := by
      by_contra h
      exact late.not_gt (Nat.blt_eq.mp (Bool.eq_true_of_not_eq_false h))
    simp only [guardedRow,onPath.1,off,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    refine ⟨?_,?_⟩
    · unfold targets at edge
      split at edge
      · rename_i code
        have cond := h.2.2
        rw [code] at cond
        have pass := onPath.2 late
        obtain ⟨n,hv,_⟩ := Option.map_eq_some_iff.mp pass
        exact (k.gates.branch H ht step hv cond).mpr pass
      simp at edge
      omega
    intro _
    have safe : 3163 ∉ (lineAt s.pc).2.dsts := by
      intro hit
      have no := h.2.1
      rw [List.contains_iff_mem.mpr hit] at no
      contradiction
    unfold OpenGate
    rw [frame 3163 safe]
    exact onPath.2 late
  have straight : z.pc = s.pc+1 := by
    unfold targets at edge
    split at edge
    · rename_i code
      rw [code] at jump
      exact (late (Nat.ble_eq.mp jump)).elim
    simp at edge
    omega
  refine ⟨straight,?_⟩
  have b := onPath.1
  simp only [running,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at b
  intro ge
  omega

omit ht in
def follow : Follow H where
  P := Equipped
  seed _ pc h := Equipped.init pc h
  step k ht b h _ := k.next (H:=H) ht b h
  remaining := remaining
  ending := ending
  active := OnPath
  start k ht _ h m b ns := debuts H ht k h m b ns
  walk := by
    intro t s z r k ht b step live ns
    have ⟨inc,meet⟩ := ticks H ht k step live.1 ns
    have ok := moving live.1 ns
    simp only [nextSite,Bool.and_eq_true,Nat.beq_eq] at ok
    constructor
    · intro small
      obtain ⟨succ,keys⟩ := stride H ht k step live ns small
      refine ⟨⟨by rw [succ]; exact ok.1.1.2,keys⟩,?_,?_⟩
      · rw [inc,succ,ok.2]
        omega
      rw [succ]
      exact ok.1.2
    intro l o ins m
    have hit := meet _ _ _ m
    have mask : (lineAt s.pc).2.mask.isSome := by
      unfold laneOp at hit
      split at hit <;> first | contradiction | rename_i eq; rw [eq]; rfl
    rw [ok.2,if_pos mask]
    omega
  atEnd live last := arrived live last

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.follow

