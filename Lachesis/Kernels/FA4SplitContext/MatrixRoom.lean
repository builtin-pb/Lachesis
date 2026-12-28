import Kernels.FA4SplitContext.MatrixRoomWait

/-! # The matrix warp never waits for space to allocate 512 tensor-memory columns

Only the leading lane of this warp can change the CTA allocator.
Its first allocation could see only the initial value. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {i k d : Nat} {v : Val}

theorem room (σ : Stall c S p f a) (rnd : σ.Round 1) (ht : t.1.val = 1)
    {b : σ.E} (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k (.acc ⟨[(some 1,.alloc t.2.1.val 1)],
      .rmw .weak (.alloc d 16) (some (.wait (.room 16))) v⟩)) : False := by
  have fresh := Room.fresh (i:=i) (k:=k) (d:=d) (w:=v) ht wait ev
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
    (some 1,.alloc t.2.1.val 1) := inferInstance
  obtain ⟨w,wr,hit,last⟩ := σ.last_done (A:=∅) (l:=(some 1,.alloc t.2.1.val 1))
    (fun e we he => .inl (fresh e we he)) (by simp)
  have val : σ.H.X.wv w = .tmem [.init] := by
    obtain ⟨l,z,he⟩ := fresh w wr hit
    simp only [In,fp,he,List.mem_singleton] at hit
    subst l
    rw [wv,he,σ.H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,by simp [σ.H.launches]⟩ (l:=.alloc t.2.1.val 1) nofun
  apply σ.answer (rnd.blocked t ht b wait) wr hit last rfl val
  · intro l; simp [In,fp_own ev,Ev.fp,lone.byte]
  simp [acc?,ev,Op.withVal,Op.answers]
  decide

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.room
