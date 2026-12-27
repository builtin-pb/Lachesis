import Kernels.MoeDispatch.Finish.Data
import Kernels.AllReduce.Observed

/-! # No dispatch epilogue instruction touches CTA storage -/

namespace Lachesis.Dispatch.Finish
open Front

variable {S : Launches} {t : S.Thread} {C : Calls}

private def Outside (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ op : Lachesis.Access Location Empty .thread, .acc op ∈ st →
    ∀ (k c off : Nat) (name : String), (some k,Loc.byte name (some (c,none)) off) ∉ op.fp

private theorem field_out (κ : Fin S.launches.length) (o x : Nat) :
    Outside (Send.field (S:=S) κ o 8 x) := by
  simp [Outside,Send.field,argumentRead,paramBytes]

private theorem read_out (q a o : Nat) (v : Told) :
    Outside (readVec (heapVec q a o 4 1) .weak v) := by
  change Outside ⟨[[.acc ⟨heapBytes q a o 4,.read .weak .ret (v.own 0)⟩]],[]⟩
  simp [Outside,heapBytes]

private theorem write_out (q a o : Nat) (v : Nat) (w : Strength Wr) :
    Outside (writeVec (heapVec q a o 4 1) w 4 [v]) := by
  change Outside ⟨[[.acc ⟨heapBytes q a o 4,.write w (v%2^32)⟩]],[]⟩
  simp [Outside,heapBytes]

private theorem shuffle_out (t : S.Thread) (m x : Nat) (v : Told) :
    Outside (shuffle (S:=S) t m x v) := by
  unfold shuffle; split <;> simp [Outside,ballot,rendezvous,StepOut.fail,History.meet]

private theorem pass_out (t : S.Thread) (m : Nat) (v : Told) :
    Outside (pass (S:=S) t m v) := by simp [Outside,pass,rendezvous,History.meet]

private theorem spin_out (q a o z : Nat) (v : Told) :
    Outside (spin (heapBytes q a o 4) z v) := by simp [Outside,spin,heapBytes]

private theorem increment_out (q a o : Nat) (w : Wr) (v : AllReduce.VectorRead) :
    Outside (Send.increment q a o w v) := by simp [Outside,Send.increment,heapBytes]

private theorem fence_out (f : Fence) :
    Outside ⟨[[.fence f]],[]⟩ := by simp [Outside]

private theorem branches {p : Prop} [Decidable p] {a b : Actions} :
    (∀ e ∈ (if p then a else b), Outside e.2) ↔
      (p → ∀ e ∈ a, Outside e.2) ∧ (¬p → ∀ e ∈ b, Outside e.2) := by split <;> simp_all

theorem Data.internal (a : Data) {i j r n u m k idx off c : Nat} {name : String}
    {rc : Record} {op : Lachesis.Access Location Empty .thread}
    (mem : (idx,rc) ∈ a.records (S:=S) t C i j r n u m)
    (hit : AllReduce.Record.Has rc k (.acc op)) :
    (some t.1.val,Loc.byte name (some (c,none)) off) ∉ op.fp := by
  have clean : ∀ e ∈ a.records (S:=S) t C i j r n u m, Outside e.2 := by
    simp only [Data.records,Data.body,trigger,Bid.records,handoff,Count.records,Flag.records,
      arrival,List.forall_mem_append,List.forall_mem_cons,branches,
      pass_out,shuffle_out,field_out,spin_out,increment_out,read_out,write_out,fence_out,
      true_and]
    simp [Outside]
  obtain ⟨st,hs,hx⟩ := hit.mem
  exact clean _ mem st hs op hx _ _ _ _

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.Data.internal
