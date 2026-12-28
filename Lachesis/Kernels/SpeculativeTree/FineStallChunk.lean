import Kernels.SpeculativeTree.FineStallGate
import Kernels.SpeculativeTree.ChunkReady

/-! # Chunk's common sixteen meetings, including five block barriers -/

namespace Lachesis.SpeculativeTree.Stall
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}

theorem chunk_schedule (P : Chunk.Plan H t) (G : Chunk.Transfers H) (h : H.Ready) :
    Schedule H t P.lane.toTrack 16 (Chunk.endStep (calls (t.1.val/3)) t) P.lane.cut
      Chunk.isBar := by
  have ok : Tracked H t P.lane.cut :=
    ⟨fun _ _ he => Chunk.ready G h _ rfl P he (.inr (.inl rfl)),
     fun _ _ _ _ _ he => P.before G h he,
     fun _ _ _ _ _ he hb => Chunk.ready G h _ rfl P he (.inl hb)⟩
  have le := Meet.upper P.walk
  refine ⟨?_,⟨_,P.walk⟩,?_,le,P.lane.agree,ok.finish,?_⟩
  · rw [P.lane.start]; rfl
  · intro m hm
    obtain ⟨lt,eq⟩ := P.meet_at hm
    refine ⟨_,lt,?_⟩
    rw [eq,Chunk.Trace.meetRecord,EventAt]
    split
    · exact ⟨_,_,rfl⟩
    exact ⟨_,_,_,rfl⟩
  have gone : Exited (S.prog.env t) (P.lane.state (Chunk.endStep (calls (t.1.val/3)) t)) := by
    rw [Exited,P.walk.here.pc,List.getElem?_eq_none (by omega)]
  exact ok.boundary (g:=Meet.Gate.ofPrefix P.lane) (sites:=fun _ _ => Chunk.site)
    P.scheduled gone le

theorem chunk_together (_v _w i : Nat) (hi : i < 16) :
    ticks Chunk.isBar i < ticks Chunk.isBar 16 :=
  (ticks_mono _ (show i ≤ 15 by omega)).trans_lt
    (ticks_step (m:=15) (f:=Chunk.isBar) rfl (by decide : 15 < 16))

end Lachesis.SpeculativeTree.Stall
