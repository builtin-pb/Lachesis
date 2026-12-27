import Kernels.SparseAttention.NamedSites
import Kernels.SparseAttention.SoftProfile

/-! # Two pair barriers and one four-warp barrier per tile

On a rescale path the additional 32 meetings are tcgen05 transfers
and waits. The counts advance once per strip of the eight, with no
further arrival at either named barrier. -/

namespace Lachesis.SparseAttention.Named
open Front Soft

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {m x y j r I : Nat} {w : Profile}

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option pp.maxSteps 230

private theorem scale {off a u : Nat} {xs : List Tree.Item} {pos f g : Nat → Nat}
    (clock : Clock H t m x y) (p : Tree.Positions (H.runs t) xs pos)
    (h : Scale.Strip t a u m off xs f g) : Clock H t (m+4) x y := by
  have a := clock.transfer p h.read
  have b := a.pass p h.ready (by intros; exact le_rfl)
  have c := b.transfer p h.store
  exact c.pass p h.finish (by intros; exact le_rfl)

private theorem rescale {a : Nat} {moves : Bool} {f : Nat → Nat}
    {xs : List Tree.Item} {pos : Nat → Nat}
    (clock : Clock H t m x y) (p : Tree.Positions (H.runs t) xs pos)
    (h : Handoff t I j a moves f m xs) :
    Clock H t (m+scaleMeets j moves) x y := by
  unfold scaleMeets
  split
  · rename_i yes
    have each : ∀ n ≤ 8, Clock H t (m+4*n) x y := by
      intro n
      induction n with
      | zero => exact fun _ => clock
      | succ n ih =>
        intro small
        obtain ⟨_,_,step⟩ := h.scale yes n small
        rw [show m+4*(n+1) = m+4*n+4 by omega]
        exact scale (ih (by omega)) p step
    exact each 8 le_rfl
  · exact clock

theorem Clock.stage {a : Stage} {s : Entry}
    (clock : Clock H t a.m x y) (step : a.Valid t (H.runs t) r I j s) :
    Clock H t (a.m+4) (x+1) y ∧ Clock H t (a.m+5) (x+2) y ∧
    Clock H t (a.after j).m (x+2) (y+1) := by
  obtain ⟨_,b0⟩ := barAt (H := H) step.body step.sites.fetch.beginTile
  have a1 := clock.pair b0
  have a2 := a1.transfer step.body step.sites.fetch.lo
  have a3 := a2.transfer step.body step.sites.fetch.hi
  have a4 := a3.pass step.body step.sites.paired.ready (by intros; exact le_rfl)
  obtain ⟨_,b4⟩ := barAt (H := H) step.body step.sites.paired.barrier
  have a5 := a4.pair b4
  obtain ⟨_,b5⟩ := barAt (H := H) step.body step.sites.barrier
  have a6 := a5.all b5
  have a7 := a6.pass step.body step.sites.vote (by intros; exact Nat.zero_le _)
  exact ⟨a4,a5,rescale a7 step.send step.handoff⟩

theorem Clock.tile (clock : Clock H t m x y) (valid : w.Valid t (H.runs t) r I m)
    (hj : j < tiles k r) :
    Clock H t (w.stage j).m (x+2*j) (y+j) := by
  induction j with
  | zero =>
    have eq : (w.stage 0).m = m := (valid.steps _ hj).count
    rw [eq]
    exact clock
  | succ j ih =>
    have eq : (w.stage (j+1)).m = ((w.stage j).after j).m := (valid.steps _ hj).count
    rw [eq,show x+2*(j+1) = x+2*j+2 by omega]
    exact ((ih (by omega)).stage (valid.steps _ (by omega))).2.2

theorem Clock.terminal (clock : Clock H t m x y) (valid : w.Valid t (H.runs t) r I m) :
    Clock H t (w.terminal k r).m (x+2*tiles k r) (y+tiles k r) := by
  have pos := two_le_tiles k r
  have low : tiles k r - 1 < tiles k r := by omega
  have h := ((clock.tile valid low).stage (valid.steps _ low)).2.2
  rw [show x+2*(tiles k r-1)+2 = x+2*tiles k r by omega,
      show y+(tiles k r-1)+1 = y+tiles k r by omega] at h
  exact h

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.Clock.terminal
