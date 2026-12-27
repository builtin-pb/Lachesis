import Kernels.SparseAttention.SoftFamily
import Kernels.SparseAttention.SoftFeedOrder

/-! # Which rendezvous protects each exchange

Scores can be reused once the new peaks have been sent. Peaks can be
reused once the next tile has begun, or after the sum barrier
on a last tile. The first output barrier protects the sum. -/

namespace Lachesis.SparseAttention.Soft
open Front
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {s t : Thread k}
  {x y : Profile} {I r m n j : Nat}

def Profile.nextBarrier (x : Profile) (k : KLaunch) (r j : Nat) :=
  if j+1 < tiles k r then (x.stage (j+1)).body.pos 0 else x.stats.pos 2

def Profile.firstOutput (x : Profile) := x.output.pos (3 + Output.loads x.last.live + 9)

theorem Profile.Valid.peak_before (h : x.Valid s (runs s) r I m) (hj : j < tiles k r) :
    (x.stage j).body.pos 33 < x.nextBarrier k r j := by
  have step := h.steps j hj
  obtain ⟨_,hx,_⟩ := step.sites.other
  have lt : (x.stage j).body.pos 33 < (x.stage j).send.stop := by
    have edge := step.body.mono (List.getElem?_eq_some_iff.mp hx).1
    change _ < (x.stage j).body.stop at edge
    rw [← step.joined] at edge
    exact edge.trans_le (step.send.mono.monotone (Nat.zero_le _))
  unfold nextBarrier
  split
  · rename_i next
    have h' := h.steps _ next
    have eq : (x.stage (j+1)).body.start = (x.stage j).send.stop := h'.start
    rw [← eq] at lt
    exact lt
  · have eq : tiles k r-1 = j := by omega
    have right : x.stats.start = (x.stage j).send.stop := by
      rw [h.ready,terminal,finalStage,eq]; rfl
    rw [← right] at lt
    exact lt.trans (h.stats.mono (by decide : 0 < 2))

theorem Profile.Valid.sum_before (h : x.Valid s (runs s) r I m) :
    x.stats.pos 3 < x.firstOutput := by
  obtain ⟨_,hx,_⟩ := h.endSites.peer
  have edge := h.stats.mono (List.getElem?_eq_some_iff.mp hx).1
  change _ < x.stats.stop at edge
  rw [← h.joined] at edge
  exact edge.trans (h.output.mono (by omega : 0 < 3 + Output.loads x.last.live + 9))

structure PeerOrder (X : Exec (ids (Thread k) Nat Nat Loc) E) (s t : Thread k)
    (x y : Profile) (r : Nat) : Prop where
  opening : ∀ j < tiles k r,
    Matched X s t ((x.stage j).body.pos 0) ((y.stage j).body.pos 0) (sync (wp s))
  scores : ∀ j < tiles k r,
    Matched X s t ((x.stage j).body.pos 18) ((y.stage j).body.pos 18) (sync (wp s))
  peak : ∀ j < tiles k r,
    Matched X s t ((x.stage j).body.pos 32) ((y.stage j).body.pos 32) .all
  sum : Matched X s t (x.stats.pos 2) (y.stats.pos 2) .all
  output : Matched X s t x.firstOutput y.firstOutput .all
  scoresFree : ∀ j < tiles k r, ∀ l < 8, Reuse X s
    ((x.stage j).body.pos (10+l)) ((x.stage j).body.pos 32)
  peakFree : ∀ j < tiles k r, Reuse X s ((x.stage j).body.pos 31) (x.nextBarrier k r j)
  sumFree : Reuse X s (x.stats.pos 1) x.firstOutput

namespace PeerOrder
variable (order : PeerOrder X s t x y r) (back : PeerOrder X t s y x r)
  (sx : x.Valid s (runs s) r I m) (ty : y.Valid t (runs t) r I n)
  (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
include order back sx ty exe ha

omit order back sx ty exe ha in
private theorem same (p : Partners s t) : sync (wp t) = sync (wp s) := by
  rw [p.warp]
  exact (by decide : ∀ w < 4, sync w = sync (peer w)) _ p.small

theorem read (p : Partners s t) (hj : j < tiles k r) :
    ∀ l < 8, ∀ a < 2, (y.stage j).tile.recv (2*l+a) =
      bits (quad (x.stage j).tile.sent l) (64*a) 64 := by
  have u := sx.steps j hj
  have v := ty.steps j hj
  refine p.scores u.sites.paired v.sites.paired exe ha ?_
  intro l hl w z put get a _
  have barrier := v.sites.paired.barrier
  rw [same p] at barrier
  exact Feed.of_barriers exe ha u.body v.body put get u.sites.paired.barrier barrier
    (order.scores j hj) (by omega) (by omega) u.body v.body u.sites.barrier v.sites.barrier
    (back.peak j hj) (v.body.mono (by omega)) (order.scoresFree j hj l hl) a

theorem maximum (p : Partners s t) (hj : j < tiles k r) :
    (y.stage j).tile.otherPeak = (x.stage j).tile.lane.peak % 2^32 := by
  have u := sx.steps j hj
  have v := ty.steps j hj
  refine p.scalar u.sites.peak v.sites.other exe ha ?_
  intro w z put get
  have used := ty.peak_before hj
  have clear := order.peakFree j hj
  by_cases next : j+1 < tiles k r
  · rw [Profile.nextBarrier,ite_eq_left next] at used clear
    have u' := sx.steps _ next
    have v' := ty.steps _ next
    have barrier := u'.sites.fetch.beginTile
    rw [← same p] at barrier
    exact Feed.of_barriers exe ha u.body v.body put get u.sites.barrier v.sites.barrier
      (order.peak j hj) (by decide) (by decide) u'.body v'.body barrier v'.sites.fetch.beginTile
      (back.opening _ next) used clear 0
  rw [Profile.nextBarrier,ite_eq_right next] at used clear
  exact Feed.of_barriers exe ha u.body v.body put get u.sites.barrier v.sites.barrier
    (order.peak j hj) (by decide) (by decide) sx.stats ty.stats sx.endSites.barrier
    ty.endSites.barrier back.sum used clear 0

theorem total (p : Partners s t) :
    y.last.peerSum = (x.finalStage k r).tile.lane.sum % 2^32 := by
  refine p.scalar sx.endSites.sum ty.endSites.peer exe ha ?_
  intro w z put get
  have send := (sx.outSites.batches 0 (by decide)).sync
  have recv := (ty.outSites.batches 0 (by decide)).sync
  simp only [Nat.zero_mul,Nat.add_zero,Output.extra,show (0:Nat) ≠ 3 by decide,↓reduceIte] at send recv
  exact Feed.of_barriers exe ha sx.stats ty.stats put get sx.endSites.barrier ty.endSites.barrier
    order.sum (by decide) (by decide) sx.output ty.output send recv back.output ty.sum_before
    order.sumFree 0

end PeerOrder
end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.PeerOrder.read
#print axioms Lachesis.SparseAttention.Soft.PeerOrder.maximum
#print axioms Lachesis.SparseAttention.Soft.PeerOrder.total
