import Kernels.FA4Backward.Main.LoadReadHolding

/-! # No tile read in a prefix sees unwritten memory

The source instruction need not be the last one before some other
visible event. A completion at an acquired barrier already identifies
the source instruction within the observed execution. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


theorem Holding.filled (b : Holding D H pos t a i j k h c p x)
    (path : Evidence D H pos) :
    ∃ u y, Writer D H pos u a i j y ∧ H.X.In y (some 1,sm c p) := by
  obtain ⟨u,⟨hu,rank,role,elect⟩,_⟩ := sender b.who.active b.peer
  rw [b.who.even,Nat.sub_zero] at rank
  have first : firstTile D u = firstTile D t := by
    rw [firstTile,firstTile,(peer_indices D b.who.even rank b.peer).2.2.2]
  have hw : i < work D u := by rw [work,first]; exact b.turn
  obtain ⟨_,_,_,_,_,issue,tc,_⟩ := b.read
  obtain ⟨_,ask,_⟩ := path.operand b.who rank b.peer b.valid issue tc b.lease.ready
  have ticket := Feed.plane_ticket hu role elect hw b.split a
  dsimp only at ticket
  obtain ⟨_,eff⟩ := ticket.reached path ask (Nat.lt_succ_self _)
  obtain ⟨_,_,hr,form⟩ := eff.shaped path hu (Feed.tile_get elect role hw b.split a)
  obtain ⟨y,rfl⟩ := form.1
  have site := hr
  unfold Tile.record at site
  obtain ⟨o,rd,cp,sg,z,own,_,ev,_,zero,_,_⟩ := tile_events path.runs site
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) :=
    Launches.lone (by simp [sm_eq])
  have mem : (some 1,sm c p) ∈ sharedBytes (block u) (a.start j) (128*a.rows) := by
    have e := rank.trans b.rank.symm
    obtain ⟨l,r⟩ := b.span
    exact mem_sharedBytes.mpr ⟨p-a.start j,by omega,by rw [e,Nat.add_sub_of_le l]⟩
  rcases (Tile.footprint (c:=D.c) (t:=u) (p:=a.start j)
    (a:=a.load D u (firstTile D u+i) j)).mpr mem with hit|hit
  · refine ⟨u,cp,⟨hu,role,elect,hw,b.split,⟨y,o,hr,own,by rw [issueOf,ev]⟩,
      obj_unit ev,by rw [Writes,acc?,ev]; rfl⟩,?_⟩
    rw [In,fp_unit ev]
    exact lone.mem.mpr hit
  have ez := zero (List.ne_nil_of_mem hit)
  refine ⟨u,z,⟨hu,role,elect,hw,b.split,⟨y,o,hr,own,by rw [issueOf,ez]⟩,
    obj_unit ez,by rw [Writes,acc?,ez]; rfl⟩,?_⟩
  rw [In,fp_unit ez]
  exact lone.mem.mpr hit

theorem Holding.cover (b : Holding D H pos t a i j k h c p x)
    (path : Evidence D H pos) (live : H.X.In x (some 1,sm c p)) :
    ∃ y, H.X.Writes y ∧ H.X.In y (some 1,sm c p) ∧ y ≠ x ∧ H.X.Cause y x := by
  obtain ⟨u,y,w,hit⟩ := b.filled path
  refine ⟨y,w.writes,hit,?_,b.receives path w live hit (Nat.lt_succ_self _)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,read⟩ := b.read
  rintro rfl
  have wr := w.writes
  simp [Writes,acc?,read,Op.writes] at wr

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Holding.cover
