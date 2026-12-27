import Kernels.SparseAttention.NamedCross
import Kernels.SparseAttention.PeerReuse
import Kernels.SparseAttention.PeerProgram

/-! # The reader finishes before reuse of each peer slot

Count pair turns around peaks and sums, four-warp turns around scores.
A store to the same slot in the protected interval would require a
strict advance of the corresponding counter. -/

namespace Lachesis.SparseAttention.Soft
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
  {w z : Profile} {x y m n i j l r I p pc : Nat} {b : Bar} {c : Fin k.nctas}

private theorem bar_index {xs : List Tree.Item} {pos : Nat → Nat}
    (exe : (k.prog d).Executes H.runs H.X)
    (clock : Clock H t m x y) (placed : Tree.Positions (H.runs t) xs pos)
    (site : Site xs i m (Tree.bar t pc b .done)) :
    turn (H.runs t) t.1 (sync (wp t)) (pos i) = x ∧
    turn (H.runs t) t.1 .all (pos i) = y := by
  obtain ⟨_,hr⟩ := barAt (H := H) placed site
  exact (barBell hr).index clock (fun _ _ _ _ _ _ _ => exe.own_event)

private theorem lastBefore (valid : w.Valid t (H.runs t) r I m)
    (hj : j < tiles k r) (final : j+1 = tiles k r) :
    (w.stage j).body.pos 32 ≤ w.stats.pos 1 + 1 := by
  have h := valid.steps j hj
  obtain ⟨_,atSite,_⟩ := h.sites.barrier
  have a := h.body.mono (List.getElem?_eq_some_iff.mp atSite).1
  change _ < (w.stage j).body.stop at a
  rw [← h.joined] at a
  have b : w.stats.start = (w.stage j).send.stop := by
    rw [valid.ready,Profile.terminal,Profile.finalStage,show tiles k r - 1 = j by omega]; rfl
  have lt : (w.stage j).body.pos 32 < w.stats.start :=
    b.symm ▸ a.trans_le (h.send.mono.monotone (Nat.zero_le _))
  exact le_trans (lt.trans (valid.stats.mono (by decide : 0 < 1))).le (Nat.le_succ _)

namespace Scratch
variable (scratch : Scratch H) (exe : (k.prog d).Executes H.runs H.X)
    (hw : wp t < 4) (valid : w.Valid t (H.runs t) r I m) (clock : Clock H t m x y)
include scratch exe hw valid clock

theorem scoresFree (hj : j < tiles k r) (hl : l < 8) :
    Reuse H.X t ((w.stage j).body.pos (10+l)) ((w.stage j).body.pos 32) := by
  have h := valid.steps _ hj
  have start := clock.tile valid hj
  have peak := (start.stage h).2.1
  have early := (bar_index exe start h.body h.sites.fetch.beginTile).2
  have late := (bar_index exe peak h.body h.sites.barrier).2
  refine scratch.reuse (a := .score l) hw h.body (h.sites.paired.send _ hl)
    (fun _ hu => ⟨.inl (exchange_range hw hl hu),.score hl hu⟩) ?_
  rw [Slot.bar,late,← early]
  exact turn_mono ((h.body.mono (by omega : 0 < 10+l)).le.trans (Nat.le_succ _))

theorem peakFree (hj : j < tiles k r) :
    Reuse H.X t ((w.stage j).body.pos 31) (w.nextBarrier k r j) := by
  have h := valid.steps _ hj
  have phase := ((clock.tile valid hj).stage h).1
  have early := (bar_index exe phase h.body h.sites.paired.barrier).1
  obtain ⟨u,hr⟩ := barAt (H := H) h.body h.sites.paired.barrier
  have after := turn_succ hr (c := t.1) (b := sync (wp t))
    (u := u.own 2) (v := u.own 3) ⟨rfl,rfl⟩
  rw [early] at after
  refine scratch.reuse (a := .scalar 229664) hw h.body h.sites.peak
    (fun _ hu => ⟨.inr (scalar_range hw (.inl rfl) hu),.scalar (.inl rfl) hu⟩) ?_
  rw [Slot.bar]
  refine le_trans ?_ (turn_mono (Nat.succ_le_succ (h.body.mono.monotone (by decide : 18 ≤ 31))))
  rw [after,Profile.nextBarrier]
  split
  · rename_i next
    have step := valid.steps _ next
    rw [(bar_index exe (clock.tile valid next) step.body step.sites.fetch.beginTile).1]
    omega
  · rw [(bar_index exe (clock.terminal valid) valid.stats valid.endSites.barrier).1]
    omega

theorem sumFree : Reuse H.X t (w.stats.pos 1) w.firstOutput := by
  have h2 := two_le_tiles k r
  have low : tiles k r-1 < tiles k r := by omega
  have h := valid.steps _ low
  have early := (bar_index exe ((clock.tile valid low).stage h).2.1 h.body h.sites.barrier).1
  have batch := valid.outSites.batches 0 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero] at batch
  have out := ((clock.terminal valid).stats valid).loaded valid.output batch
  have late : turn (H.runs t) t.1 (sync (wp t)) w.firstOutput = x+2*tiles k r :=
    (bar_index exe out valid.output batch.sync).1
  refine scratch.reuse (a := .scalar 230176) hw valid.stats valid.endSites.sum
    (fun _ hu => ⟨.inr (scalar_range hw (.inr rfl) hu),.scalar (.inr rfl) hu⟩) ?_
  rw [Slot.bar,late]
  refine le_trans ?_ (turn_mono (lastBefore valid low (by omega)))
  rw [early]
  omega

end Scratch

theorem Family.ordered (F : Family k H.runs c r I) (clock : F.Timed H p)
    (exe : (k.prog d).Executes H.runs H.X) (only : PeerOnly H)
    (serial : ∀ t, H.runs t ≠ [] → wp t < 4 → Serial t (H.runs t)) : F.Ordered H.X := by
  have proof : Scratch H := ⟨only,serial⟩
  intro b hb h hh
  have other : 1-b < 2 := by omega
  have left := F.valid _ other _ hh
  have right := F.valid _ hb _ hh
  have lp := clock _ other _ hh
  have rp := clock _ hb _ hh
  have pair := F.partners hb hh
  have hw : wp (F.thread (1-b) h) < 4 := by rw [F.warp other hh]; omega
  have each {j : Nat} (hj : j < tiles k r) := tileCross lp rp left right pair hj
  have end_ := afterCross lp rp left right pair.block
  exact ⟨fun _ hj => openingCross lp rp left right pair hj,fun _ hj => (each hj).1,
    fun _ hj => (each hj).2,end_.1,end_.2,
    fun _ hj _ hl => proof.scoresFree exe hw left lp hj hl,
    fun _ hj => proof.peakFree exe hw left lp hj,proof.sumFree exe hw left lp⟩

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Family.ordered
