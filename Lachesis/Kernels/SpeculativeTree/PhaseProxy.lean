import Kernels.SpeculativeTree.ChunkInstruction
import Kernels.SpeculativeTree.ChunkStorage
import Kernels.SpeculativeTree.FinalWrite

/-! # Even an unclassified final publication uses the CTA address and generic proxy -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
  {t : S.Thread} {i k : Nat} {w : H.E} {a : Access Location Empty .thread}

open private heap from Kernels.SpeculativeTree.ChunkStorage in
theorem shared_write (ht : t.1.val%3 = 2) (he : H.X.ev w = .own t (t,i) k (.acc a))
    (hw : H.X.Writes w) (loc : Chunk.LocalByte a) :
    H.X.address w = some 0 ∧ H.X.proxy w = .generic ∧ H.X.tcgen05 w = false := by
  obtain ⟨j,f,eq,hf⟩ := H.own he
  have hx := Private.access H hf
  have ordinary : Private.Plain a.op ∧ Dispatch.Private.Lookup (S:=S) t a.fp := by
    rcases hx with h|h|⟨_,_,h⟩
    · exact h
    all_goals simp [Chunk.LocalByte,h,bar,meet] at loc
  obtain ⟨fp,op⟩ := a
  obtain ⟨plain,look⟩ := ordinary
  have wr : op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using hw
  refine ⟨?_,?_⟩
  · cases fp with
    | nil => simp [Chunk.LocalByte] at loc
    | cons l ls =>
      obtain ⟨_,_,_,_,hl⟩ := look l (by simp)
      rw [History.locate] at hl
      obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [address,he]
      apply Launches.address_own
      rintro m b rfl
      have gl : ∃ u ∈ H.X.fp w, H.X.space u = .global := by
        rw [fp_own he,H.graph.space]
        refine ⟨_,List.mem_map_of_mem (a:=(some t.1.val,Loc.heap m b)) (by simp [Ev.fp]),?_⟩
        exact Launches.space_byte t.1 (.heap m b)
      obtain ⟨_,_,_,_,eq⟩ := Last.write H ht he wr gl
      rw [eq] at loc
      exact heap loc
  · simp only at plain
    unfold Private.Plain at plain
    split at plain <;> first | contradiction | simp [proxy,tcgen05,he]

end Lachesis.SpeculativeTree.History
