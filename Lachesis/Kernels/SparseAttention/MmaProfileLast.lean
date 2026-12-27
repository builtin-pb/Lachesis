import Kernels.SparseAttention.MmaProfileLoad

/-! # Every handoff reduced to a barrier phase and exclusion of competing writers -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {r p I j h e b a z : Nat} {w : Profile t (H.runs t) r p I}
    {F : Soft.Family k H.runs t.1 r I} {M : Events H.X w}

namespace Events
variable (M : Events H.X w) (exe : (k.prog d).Executes H.runs H.X)
    (sync : Synced H) (producer : Tree.Stamped (H.AtTick t) w.items w.pos)

include exe sync producer

theorem scaleLoad (soft : F.Stamped H.AtTick)
    (hj : j < tiles k r) (nz : 0 < j) (hb : b < 2) (hh : h < 64)
    (yes : ((F.lane b h).stage j).tile.moves = true) (he : e < 512) (side : e/128%2 = b) :
    Loaded H (M.result (j-1) e) (F.thread b h)
      (((F.lane b h).stage j).send.pos (Soft.oldPV j+6+5*(cellCol e/32))) (cellCol e) := by
  have step := (F.valid _ hb _ hh).steps _ hj
  have wait := step.handoff.previous (Nat.ne_of_gt nz)
  rw [show I+j-1 = I+(j-1) by omega] at wait
  exact M.fromValue exe sync producer (h := h) (by omega) he hh (F.block _ hb _ hh)
    (by rw [F.index _ hb _ hh,side,Nat.add_comm h]) rfl step.send
    ((soft _ hb _ hh).steps _ hj).2 wait (step.handoff.enter ⟨Nat.ne_of_gt nz,yes⟩)
    (by omega) (by omega)

theorem outputLoad (soft : F.Stamped H.AtTick)
    (hb : b < 2) (hh : h < 64) (ha : a < 4) (hz : z < 64) :
    let y := F.lane b h
    Loaded H (M.result (tiles k r-1) (64*Output.strip b a+z)) (F.thread b h)
      (y.output.pos (3+a*Output.period (F.thread b h) y.last.live)) (64*a+z) := by
  have valid := F.valid _ hb _ hh
  have wait := valid.outSites.wait
  have := two_le_tiles k r
  rw [show I+tiles k r-1 = I+(tiles k r-1) by omega] at wait
  dsimp only
  exact M.fromValue exe sync producer (h := h) (by omega) (by unfold Output.strip; omega) hh
    (F.block _ hb _ hh) (by rw [F.index _ hb _ hh]; unfold Output.strip; omega)
    (by unfold cellCol Output.strip; omega) valid.output (soft _ hb _ hh).output
    wait valid.outSites.after (by decide) (by omega)

end Events

theorem Pairs.paired (last : Pairs M F (LastCell H.X) (Between H.X))
    (exe : (k.prog d).Executes H.runs H.X) (sync : Synced H)
    (producer : Tree.Stamped (H.AtTick t) w.items w.pos) (soft : F.Stamped H.AtTick) :
    Paired M F := by
  have ready := sync.ready producer soft
  refine ⟨last.cp,last.qk,last.pv,?_,?_,?_,?_,?_⟩
  · intro j hj b hb h hh l hl rd v x ev read
    exact ⟨M.fromScore exe sync producer soft hj hb hh hl rd v x ev read,
      last.score j hj b hb h hh l hl rd v x ev read⟩
  · intro j hj u hu h hh l hl wr fp n ev
    exact ⟨M.published exe ready hj hu hh hl ev,last.publish j hj u hu h hh l hl wr fp n ev⟩
  · intro j hj nz h hh e he b keep
    exact ⟨M.kept exe hj nz he,last.keep j hj nz h hh e he keep⟩
  · intro j hj nz b hb h hh s yes e he side off
    have order := last.scale j hj nz b hb h hh yes e he side
    constructor
    · intro rd u v head read
      exact ⟨M.scaleLoad exe sync producer soft hj nz hb hh yes he side rd u v head read,
        order.1 rd u v head read⟩
    · intro wr u n head write
      exact ⟨M.rescaled exe ready hj nz hb hh yes he side head write,
        order.2 wr u n head write⟩
  · intro b hb h hh y live a ha z hz rd u v head read
    exact ⟨M.outputLoad exe sync producer soft hb hh ha hz rd u v head read,
      last.output b hb h hh live a ha z hz rd u v head read⟩

end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Pairs.paired
