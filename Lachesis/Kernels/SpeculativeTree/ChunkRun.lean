import Kernels.SpeculativeTree.ChunkPlane
import Kernels.SpeculativeTree.ChunkOutput
import Kernels.SpeculativeTree.ChunkMembership
import Kernels.SpeculativeTree.ChunkCorrect

/-! # A chunk thread through the exit after its sixteenth meeting

Parameter and global reads agree with the batch. The trace includes
arbitrary replies to the shared accesses and warp meetings. -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000 in
theorem run (H : History S programs n calls) (ht : t.1.val%3 = 1)
    {T : LaneTrack (calls (t.1.val/3)) t}
    (start : T.state 0 = (S.prog.env t).start) :
    let x := calls (t.1.val/3)
    ∃ d : Trace, d.Fits x (batch x t) (chunk x t) t.2.2.val ∧
      T.Walk 0 (endStep x t) (S.prog.env t).code.length 16 [] (d.events x t) := by
  intro x
  have h := H.chunk_text (t:=t) ht
  have p := local_words H ht (T:=T) start
  obtain ⟨s₀,fs₀,p⟩ := first_sweep p h
  obtain ⟨d₀,fd₀,p⟩ := first_plane H ht p
  obtain ⟨z₀,s₁,d₁,fs₁,fd₁,p⟩ := second_plane H ht p
  obtain ⟨z₁,table,d₂,fd₂,p⟩ := third_plane H ht p
  have p := output_words H ht p
  obtain ⟨flag,p⟩ := finish H ht p
  let d : Trace :=
    ⟨s₀,s₁,high x t,table,fun n => [d₀,d₁,d₂].getD n d₀,fun n => [z₀,z₁].getD n z₀,flag⟩
  refine ⟨d,⟨fs₀,fs₁,rfl,?_⟩,p⟩
  intro hz s hs
  interval_cases s
  · exact fd₀ hz
  · exact fd₁ hz
  · exact fd₂ hz

#print axioms run
end Lachesis.SpeculativeTree.Chunk
