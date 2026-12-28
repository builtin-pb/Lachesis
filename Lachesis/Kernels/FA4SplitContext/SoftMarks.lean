import Kernels.FA4SplitContext.SoftNumber
import Kernels.FA4SplitContext.SoftLink
import Kernels.FA4SplitContext.CorrReads

/-! # Inversion of records counted by the handoff protocol -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {x u pc m : Nat} {g : Fin 4}
  {r : Record} {l : Location} {halt : Bool} {fp : List Location}

theorem bar_mark (h : mark 2 [l] r = true) :
    ∃ v, r.own[2]? = some [.acc ⟨[l],bar v⟩] := by
  obtain ⟨op,ok,h⟩ := marked h
  change (op == bar (op.rv?.getD (.num 0))) = true at ok
  exact ⟨op.rv?.getD (.num 0),by rw [h,← eq_of_beq ok]⟩

theorem update_mark (h : mark 0 fp r = true) :
    ∃ v, r.own[0]? = some [.acc ⟨fp,update v⟩] := by
  obtain ⟨op,ok,h⟩ := marked h
  change (op == update (op.rv?.getD (.num 0))) = true at ok
  exact ⟨op.rv?.getD (.num 0),by rw [h,← eq_of_beq ok]⟩

theorem count_bar {v} (h : r.own[2]? = some [.acc ⟨[l],bar v⟩]) :
    mark 2 [l] r = true := by simp [mark,h]

theorem count_update {v} (h : r.own[0]? = some [.acc ⟨fp,update v⟩]) :
    mark 0 fp r = true := by simp [mark,h]

theorem count_wake {op} (h : r.own[1]? = some [.acc ⟨fp,op⟩]) :
    mark 1 fp r = true := by simp [mark,h,indexed]

theorem row_id (ht : t.1.val=1) :
    (S.prog.env t).bar (Corr.Fix.slot t.2.2.val u) = row t.2.1.val u (sub t) := by
  rw [History.bar,ht]
  rfl

theorem row_same {v : Nat} {w : Fin 4} (hu : u<2) (hv : v<2)
    (h : row x u g = row x v w) : u=v ∧ g=w := by
  have same : id u g = id v w := by simpa [row] using h
  have val := congrArg Fin.val same
  simp only [id] at val
  split_ifs at val <;> exact ⟨by omega,Fin.ext (by omega)⟩

theorem counted (ht : t.1.val=1)
    (shape : (Prepare.named (S.prog.env t) pc (Corr.Fix.slot t.2.2.val u) 64 halt).shape m r)
    (reply : (Prepare.named (S.prog.env t) pc (Corr.Fix.slot t.2.2.val u) 64 halt).reply r) :
    mark 2 [row t.2.1.val u (sub t)] r = true := by
  obtain ⟨s,V,_,_,rfl⟩ := Prepare.named_done shape reply
  rw [row_id ht]
  exact count_bar (v:=V.own 2) rfl

theorem marker_slot (ht : t.1.val=1) {v}
    (shape : (Prepare.named (S.prog.env t) pc (Corr.Fix.slot t.2.2.val u) 64 halt).shape m r)
    (raw : r.own[2]? = some [.acc ⟨[l],bar v⟩]) :
    l = row t.2.1.val u (sub t) := by
  obtain ⟨s,V,_,_,rfl|⟨rfl,_⟩⟩ := shape
  · rw [row_id ht] at raw
    change (some [.acc ⟨[row t.2.1.val u (sub t)],bar (V.own 2)⟩] : Option (List (Ev Location))) =
      some [.acc ⟨[l],bar v⟩] at raw
    cases raw
    rfl
  simp [StepOut.fail] at raw

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.counted
