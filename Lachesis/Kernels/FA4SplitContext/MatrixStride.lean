import Kernels.FA4SplitContext.MatrixEquipped
import Proofs.Kit.Warp.Later

/-! # A tensor reader's sequence of warp meetings -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem ticks (k : Equipped t s)
    (step : Next (S.prog.env t) s r z) (b : running s.pc)
    (ns : ¬stop (lineAt s.pc)) :
    z.meets = s.meets + (if (lineAt s.pc).2.mask.isSome then 1 else 0) ∧
    ∀ l o ins, Warp.MeetR r l o ins → laneOp s.pc (lineAt s.pc) := by
  have ok := moving b ns
  simp only [nextSite,Bool.and_eq_true] at ok
  have allowed := Bool.or_eq_true_iff.mp ok.1.1.1.1
  cases hit : (lineAt s.pc).2.mask.isSome
  · have absent : ∀ {s' z' : State} {r' : Record},
        s'.pc = s.pc → Valid (S.prog.env t) s' r' z' →
        ¬∃ l o ins, Warp.MeetR r' l o ins := by
      rintro s' z' r' eq h ⟨l,o,ins,meet⟩
      obtain ⟨_,_,code,facts⟩ := Warp.stepFacts h
      have here := (line_of H ht code).2
      rw [←eq,here] at hit
      exact Bool.noConfusion (hit.symm.trans (facts.meet _ _ _ meet).1)
    have no : ¬∃ l o ins, Warp.MeetR r l o ins := by
      rcases step with h|h
      · exact absent rfl h
      cases h with
      | error => simp [Warp.MeetR,Warp.fail_at]
      | @unset _ _ w _ full _ _ _ _ v _ =>
        simpa [Warp.MeetR,Warp.fail_at] using absent (s':={s with regs:=full}) rfl v
    refine ⟨?_,fun l o ins h => (no ⟨l,o,ins,h⟩).elim⟩
    rw [(Warp.next_meets step).1,if_neg no]
    rfl
  have good := allowed.resolve_left (by simp [hit])
  obtain ⟨v,guard⟩ := k.issue (H:=H) ht step b good
  obtain ⟨g,op,code,facts⟩ := Warp.stepFacts v
  have line := (line_of H ht code).2
  rw [line] at guard hit
  change g = none at guard
  subst g
  refine ⟨?_,fun _ _ _ _ => good⟩
  rw [facts.meets,if_pos ⟨rfl,hit⟩]
  rfl

theorem debuts (k : Equipped t s)
    (step : Next (S.prog.env t) s r z) {l o ins}
    (meet : Warp.MeetR r l o ins) (b : running s.pc) (ns : ¬stop (lineAt s.pc)) :
    OnPath s := by
  refine ⟨b,?_⟩
  intro late
  have op := (ticks H ht k step b ns).2 _ _ _ meet
  have h := List.all_eq_true.mp guards_ok _ (List.mem_range.mpr (hot_bound b))
  have off : Nat.blt s.pc 4046 = false := by
    by_contra h
    exact late.not_gt (Nat.blt_eq.mp (Bool.eq_true_of_not_eq_false h))
  simp only [guardedRow,b,off,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  unfold laneOp at op
  split at op
  · rename_i line
    rw [line] at h
    exact k.gates.passed h.2.2
  · rw [off] at op; contradiction
  · simp only [Bool.or_eq_true,Nat.beq_eq] at op
    omega
  contradiction

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.ticks

