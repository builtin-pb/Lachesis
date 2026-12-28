import Kernels.SpeculativeTree.FineStallLocal
import Kernels.SpeculativeTree.FineStallPosition
import Kernels.SpeculativeTree.FineStallChunk
import Kernels.SpeculativeTree.FineStallFinal

/-! # No stalled round of the stream

Walk has no blocking access. All warps in chunk have the same sixteen
meetings. In final, warp zero performs an extra scan but takes the
same CTA barriers as the rest of its block. -/

namespace Lachesis.SpeculativeTree.Stall
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

theorem no_round (σ : Stall S n calls) {k : Nat} (rk : σ.Round k)
    (G : Chunk.Transfers σ.H) (p : Fine.Plans σ.H)
    (valid : ∀ (t : S.Thread) (ht : t.1.val%3 = 2), t.1.val = k →
      Tracked σ.H t (p.atThread t ht).lane.cut) : False := by
  obtain ⟨t,ht,b,wait⟩ := rk.pending
  by_cases chunk : t.1.val%3 = 1
  · apply local_progress rk ht wait (fun _ => 16) (fun _ => Chunk.isBar) chunk_together
    intro u hu _
    have stage : u.1.val%3 = 1 := by rw [hu,chunk]
    exact (chunk_schedule (Chunk.view σ.H u stage) G σ.accepts).position
      (rk.peers u (by rw [hu,ht]))
  have ne := (σ.pending_offer wait).1
  have final : t.1.val%3 = 2 := by omega
  let x := calls (t.1.val/3)
  let a := t.2.1.val
  let last := fun w : Nat => if CoarseStage.crossing x a = none then 2
    else if Fine.index x a = x.vocab then (if w = 0 then 32 else 22)+6
    else (if w = 0 then 32 else 22)+4
  apply local_progress rk ht wait (fun w => last w+1) (finalBar x a)
    (final_together x a last (fun _ => rfl))
  intro u hu hb
  have stage : u.1.val%3 = 2 := by rw [hu,final]
  have here : u.1.val = k := by rw [hu,ht]
  have h := (final_schedule (p.atThread u stage) stage (valid u stage here)).position
    (rk.peers u here)
  have eq : Fine.warpMeets u = if u.2.2.val/32 = 0 then 32 else 22 := by
    unfold Fine.warpMeets
    split_ifs <;> omega
  simp only [Fine.lastMeet,eq,hb,congrArg Fin.val hu] at h
  exact h

end Lachesis.SpeculativeTree.Stall
#print axioms Lachesis.SpeculativeTree.Stall.no_round
