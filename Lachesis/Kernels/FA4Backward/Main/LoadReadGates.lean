import Kernels.FA4Backward.Main.ComputeValueTags
import Kernels.FA4Backward.Main.LoadReadBurst

/-! # Counting the warpgroup's own epilogue barriers

No counted barrier of ID 1 or 2 occurs before the four bursts.
In particular, the operand addresses passed to the tensor check
are aligned even in the lanes at the start of a group. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 14500
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i j k g n pc : Nat}
    {x : Grad} {f l : List Act} {a : Act}

open Classical in
noncomputable def gateMark (t : S.Thread) (a : Act) : Option Unit :=
  if ∃ pc, a = .barrier t pc (bid t) 128 true then some () else none

theorem seat_size (t : S.Thread) :
    Named.size (bid t) = 128 ∧ bid t ≠ 5 ∧ (bid t).val ∈ [1,2] := by
  have eq : bid t = 1 ∨ bid t = 2 := by
    have g : group t = 0 ∨ group t = 1 := by unfold group; omega
    rcases g with h|h
    · exact .inl (Fin.ext (show group t+1=1 by omega))
    exact .inr (Fin.ext (show group t+1=2 by omega))
  rcases eq with e|e <;> rw [e] <;> decide

theorem seat (hw : 4 ≤ warp t ∧ warp t < 12) : Named.Seat t (bid t) := by
  have width := (seat_size t).1
  have low : (bid t).val = warp t / 4 % 2 +1 := rfl
  refine ⟨?_,?_,?_⟩
  · have mem := (seat_size t).2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    tauto
  · unfold warp at low hw
    unfold Named.lo
    split_ifs <;> omega
  rw [width]
  unfold warp at low hw
  unfold Named.lo
  split_ifs <;> omega

theorem gatePhase (D : Setup S) (t : S.Thread) (hj : j ≤ (Main.actions D t).length) :
    Named.phase D t (bid t) j = (((Main.actions D t).take j).filterMap (gateMark t)).length := by
  classical
  induction j with
  | zero => simp [Named.phase]
  | succ i ih =>
    have hi : i < (Main.actions D t).length := hj
    rw [Named.phase,ih hi.le,List.take_succ_eq_append_getElem hi,List.filterMap_append,List.length_append]
    let a := (Main.actions D t)[i]
    have eq : (∃ w, Named.Tag D t (bid t) i w) ↔ ∃ pc, a = .barrier t pc (bid t) 128 true := by
      constructor
      · rintro ⟨w,h,pc,r⟩
        obtain rfl : w = true := by
          cases w
          · exact False.elim ((seat_size t).2.1 (h rfl))
          rfl
        rw [List.getElem?_eq_getElem hi,(seat_size t).1] at r
        exact ⟨pc,Option.some.inj r⟩
      rintro ⟨pc,e⟩
      exact ⟨true,nofun,pc,by rw [List.getElem?_eq_getElem hi,(seat_size t).1]; exact congrArg some e⟩
    rw [ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)]
    change _ + _ = _ + ([a].filterMap (gateMark t)).length
    simp only [List.filterMap_cons,List.filterMap_nil,gateMark]
    split <;> rfl

theorem gateMark_bar (t : S.Thread) (pc : Nat) :
    gateMark t (.barrier t pc (bid t) 128 true) = some () :=
  by unfold gateMark; exact if_pos ⟨pc,rfl⟩

theorem gateMark_other (ne : ∀ pc, point a ≠ some (.check pc (bid t).val)) :
    gateMark t a = none := by
  unfold gateMark
  apply if_neg
  rintro ⟨pc,rfl⟩
  exact ne pc rfl

theorem gateMark_zero {f : Nat → Record → Prop} :
    gateMark t (.check pc 0 f) = none := by
  apply gateMark_other
  intro k e
  have bad := (Point.check.inj (Option.some.inj e)).2
  simp [bid] at bad

theorem gateMark_local {f : Record → Prop} : gateMark t (.localStep f) = none :=
  gateMark_other fun _ => nofun

theorem gateMark_skip {p : Prop} [Decidable p] (h : f.filterMap (gateMark t) = []) :
    (gate p f).filterMap (gateMark t) = [] := by
  unfold gate
  split
  · exact h
  rfl

theorem gateMark_pick (h : f.filterMap (gateMark t) = []) :
    (picked D t pc f).filterMap (gateMark t) = [] := by
  unfold picked
  rw [List.filterMap_cons,show gateMark t (Main.elect t pc) = none from gateMark_zero]
  exact gateMark_skip h

theorem gateMark_load (t : S.Thread) (pc q : Nat) (hq : q%16 = 0) :
    gateMark t (.tcLoad t pc q) = none := by
  apply gateMark_other
  intro k e
  have eq : Reduce.address t q = (bid t).val := (Point.check.inj (Option.some.inj e)).2
  unfold Reduce.address FA4Causal.Act.tcAdr bid group at eq
  dsimp only at eq
  omega

open private Named.Common Named.program from Kernels.FA4Backward.Main.NamedPending in
theorem pre_no_mark (D : Setup S) (t : S.Thread) :
    (Load.statBook D t).pre.filterMap (gateMark t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  apply gateMark_other
  intro pc
  change a ∈ Load.lead D t ++ Compute.before t at ha
  rcases List.mem_append.mp ha with left|right
  · cases Named.program D t a left <;> simp [point,fixed,Main.elect,together,firstAction,bid]
  simp only [Compute.before,List.mem_cons,List.not_mem_nil,or_false] at right
  rcases right with rfl|rfl|rfl <;> simp [point,Act.barrier,bid,group] <;> omega

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.gatePhase
