import Kernels.FA4Backward.Main.LoadReadLoader
import Kernels.FA4Backward.Main.LoadReadConsumers
import Kernels.FA4Backward.Main.LoadReadInput

/-! # All writers of tensor tiles are TMA operations or epilogue spills -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


theorem StatFill.body (a : StatFill D H pos t z i x)
    (all : S.prog.Executes H.runs H.X) :
    ∃ o e w, (H.runs t)[pos t (z.sendAt true D t i 1)]? =
      some (record D t (statBuffer z) (firstTile D t+i) (statBase z) z.ready w) ∧
      H.X.ev o = .own t (t,pos t (z.sendAt true D t i 1)) 0 (.issue .bulkMb) ∧
      H.X.ev x = .unit o ⟨sharedBytes (block t) (statBase z) 512,.copy e⟩ := by
  obtain ⟨o,w,hr,own,part⟩ := a.instruction
  obtain ⟨e,ev⟩ := unitOf_some part
  unfold record at hr
  obtain ⟨o',r,b,s,y,_,read,copy,sig,_,only,cover⟩ := tile_events all hr
  have eq := only _ _ own
  subst o'
  rcases cover x e ev with rfl|rfl|rfl|⟨bad,_⟩
  · have wr := a.writes
    simp [Writes,acc?,read,Op.writes] at wr
  · exact ⟨o,r,w,hr,own,copy⟩
  · have num := a.numeric
    rw [obj_unit sig] at num
    cases num
  exact (bad rfl).elim

theorem StatFill.region (w : StatFill D H pos t z i x)
    (all : S.prog.Executes H.runs H.X)
    (hit : H.X.In x (some 1,sm c p)) :
    block t = c ∧ statBase z ≤ p ∧ p < statBase z+512 ∧ StatsByte p := by
  obtain ⟨_,_,_,_,_,ev⟩ := w.body all
  rw [In,(fp_unit ev).trans (Reduction.shared_map S _ _ 512)] at hit
  obtain ⟨j,hj,eq⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at eq
  refine ⟨by omega,by omega,by omega,?_⟩
  unfold StatsByte
  unfold statBase at eq
  split at eq <;> omega

theorem Traffic.writers (traffic : Traffic D H pos) (all : S.prog.Executes H.runs H.X) :
    TileWriters D H pos := by
  intro e c p hp wr hit live
  obtain ⟨t,j,a,m,r,ht,site,hr,form,here⟩ := traffic (.inl hp) live (.inr wr) hit
  cases site with
  | loader tag =>
    rcases tag.data (pos:=pos) all (by unfold TileByte at hp; omega) hr form here hit with
      ⟨g,i,k,w⟩|⟨z,i,w⟩
    · exact .inl ⟨t,g,i,k,w⟩
    have range := (w.region all hit).2.2.2
    unfold TileByte at hp
    unfold StatsByte at range
    omega
  | mma hw even elect get =>
    obtain ⟨u,v,rfl⟩ := form.1
    obtain ⟨_,_,_,_,_,_,_,_,ev,_⟩ := mma_input hr here hit
    simp [Writes,acc?,ev,Op.writes] at wr
  | statistic hw hi get =>
    obtain ⟨_,_,_,ev⟩ := stats_read form hr here
    simp [Writes,acc?,ev,Op.writes] at wr
  | store hw get =>
    obtain ⟨d,s,k,w⟩ := spill_of_store (pos:=pos) ht hw get hr form here
    exact .inr ⟨t,d,s,k,w⟩
  | reduce hw get =>
    obtain ⟨u,rfl⟩ := form.1
    obtain ⟨_,_,ev⟩ := reduce_read hr here hit
    simp [Writes,acc?,ev,Op.writes] at wr

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Traffic.writers
