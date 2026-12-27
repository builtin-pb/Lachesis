import Kernels.SparseAttention.SafetyExchange
import Kernels.SparseAttention.OutputPlan

/-! # Output copies read their entire source from shared memory -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front Box

variable {k : KLaunch} {t : Thread k} {q : Tree}
    {c o r i j a s : Nat} {f : Nat → Nat} {live : Bool}

private theorem chunk {next : Told → Pick → Tree}
    (more : ∀ u v, Checks k (next u v)) :
    Checks k (.ask (Output.chunk c o a f) next) := by
  refine .step ?_ more
  rintro m u v _ ⟨y,_,rfl⟩
  exact ⟨Stages.one Clean.shared (by simp [smBytesAt]),by simp⟩

private theorem write (more : Checks k q) : Checks k (Tree.oWrite t s j a f q) :=
  batch (fun _ _ _ cont => chunk fun _ _ => cont) more

private theorem nonempty : Head.out.host k r i ≠ [] := by
  have ex : (0,0,0) ∈ indices 64 Head.out.width := mem_indices.mpr (by decide)
  intro h
  have h' : hostAt k (Head.out.atGlobal k r i (0,0,0)) ∈ Head.out.host k r i :=
    List.mem_map.mpr ⟨_,ex,rfl⟩
  rw [h] at h'
  cases h'

private theorem send (more : Checks k q) : Checks k (Tree.oSend t r s j q) := by
  unfold Tree.oSend
  split
  · refine elect ?_
    split
    · refine record ?_ more
      intro u
      refine ⟨by simp [Stages,storeRec],?_⟩
      intro st h a ha
      obtain rfl := List.mem_singleton.mp h
      rcases List.mem_cons.mp ha with he|he
      · subst a
        refine Unit.clean ?_ (fun _ => rfl)
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        nofun
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨fun e => (nonempty e).elim,nofun⟩
    · exact more
  · exact more

private theorem syncOut (more : Checks k q) : Checks k (Tree.oBarrier t j q) := by
  refine fence ?_
  split
  · exact fence (bar more)
  · exact bar more

private theorem outBatch (more : Checks k q) :
    Checks k (Tree.oBatch t r s j live a q) := by
  unfold Tree.oBatch
  split
  · exact tcRead Clean.cells fun _ _ => tcWait (write (syncOut (send more)))
  · exact write (syncOut (send more))

theorem output (more : Checks k q) :
    Checks k (Tree.output t r i live a q) := by
  refine wait (fence (fence (batch ?_ (record ?_ more))))
  · exact fun _ _ _ cont => outBatch cont
  · exact fun _ => ⟨by simp [Stages],by simp⟩

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.output
