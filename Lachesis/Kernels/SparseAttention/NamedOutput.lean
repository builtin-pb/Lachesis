import Kernels.SparseAttention.NamedStage

/-! # Five four-warp barriers at row end

After the sum, each of four batches has one named barrier. The
optional Tensor Memory reads and elections change the local meeting
counter independently of these five barrier turns. -/

namespace Lachesis.SparseAttention.Named
open Front Soft Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {m x y j r I : Nat} {w : Profile}

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 220

theorem Clock.stats (clock : Clock H t (w.terminal k r).m x y)
    (valid : w.Valid t (H.runs t) r I m) :
    Clock H t ((w.terminal k r).m+2) x (y+1) := by
  obtain ⟨_,s⟩ := barAt (H := H) valid.stats valid.endSites.barrier
  exact (clock.all s).pass valid.stats valid.endSites.vote (by intros; exact Nat.zero_le _)

theorem Clock.loaded {xs : List Tree.Item} {pos f g : Nat → Nat} {s a off : Nat} {live : Bool}
    (clock : Clock H t m x y) (p : Tree.Positions (H.runs t) xs pos)
    (batch : Batch t r s j a m off live xs f g) :
    Clock H t (m+loads live) x y := by
  cases live
  · exact clock
  · have rd := clock.transfer p (batch.load rfl)
    exact rd.pass p (batch.ready rfl) (by intros; exact le_rfl)

private theorem batch {xs : List Tree.Item} {pos f g : Nat → Nat} {s a off : Nat} {live : Bool}
    (clock : Clock H t m x y) (p : Tree.Positions (H.runs t) xs pos)
    (batch : Batch t r s j a m off live xs f g) :
    Clock H t (m+meetings t live) x (y+1) := by
  have h := clock.loaded p batch
  obtain ⟨_,b⟩ := barAt (H := H) p batch.sync
  have a := h.all b
  rw [meetings,← Nat.add_assoc,← Nat.add_assoc,elects]
  split
  · rename_i hw
    exact a.pass p (batch.elect hw) (by intros; exact Nat.zero_le _)
  · exact a

theorem Clock.batchAt (clock : Clock H t ((w.terminal k r).m+2) x y)
    (valid : w.Valid t (H.runs t) r I m) (hj : j ≤ 4) :
    Clock H t ((w.terminal k r).m+2+j*meetings t w.last.live) x (y+j) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact clock
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact batch (ih (by omega)) valid.output (valid.outSites.batches _ hj)

theorem Clock.row (clock : Clock H t m x y) (valid : w.Valid t (H.runs t) r I m) :
    Clock H t (w.after t r) (x+2*tiles k r) (y+tiles k r+5) := by
  have h := ((clock.terminal valid).stats valid).batchAt valid (j := 4) le_rfl
  have eq : 4*meetings t w.last.live = meets t w.last.live := by
    unfold meetings loads elects meets
    omega
  rw [eq] at h
  exact h

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.Clock.row
