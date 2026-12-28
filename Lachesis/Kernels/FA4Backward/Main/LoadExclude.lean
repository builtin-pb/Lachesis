import Kernels.FA4Backward.Main.Basic
import Kernels.FA4Backward.Main.LoadExcludeCopy
import Kernels.FA4Backward.Main.LoadLoop

/-! # Handle census for the load warp

The active step index gives placement of both the Qᵗ source and
the following Q and G sources. Elections can only remove
actions. Thus the result holds also for a lane that issued no copy. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Handle

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {pc i j p r tx bit : Nat} {sc : Scope} {z : Tile.Plane} {x : Buffer}

theorem wait_basic (sep : p ∈ Init.offsets) :
    Basic D t (wait t p sc bit) :=
  Basic.poll sep

theorem expect_basic (sep : p ∈ Init.offsets) :
    ∀ a ∈ expect D t pc p tx, Basic D t a :=
  picked_basic (one_basic (Basic.signal sep))

theorem tensor_basic (h : Active D t) (hi : i < D.c.tiles) (hj : j < 2) :
    ∀ a ∈ tensor D t pc z i j, Basic D t a := by
  have hp : 1024 ≤ z.start j := by cases z <;> simp only [Tile.Plane.start] <;> omega
  have hr : z.barrier ∈ Init.offsets := by cases z <;> decide
  exact picked_basic (one_basic (Basic.tile (z.valid h hi hj) hp hr))

theorem stats_basic (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles) (hp : 1024 ≤ p) (hr : r ∈ Init.offsets) :
    ∀ a ∈ stats D t pc x i p r, Basic D t a :=
  picked_basic (one_basic (Basic.bulk hx hi hp hr))

theorem start_basic (h : Active D t) : ∀ a ∈ start D t, Basic D t a := by
  have hi := first_lt h
  dsimp only [start]
  refine append_basic (append_basic (append_basic (append_basic (append_basic (append_basic ?_ ?_) ?_) ?_) ?_) ?_) ?_
  refine append_basic (append_basic (append_basic (append_basic (append_basic (append_basic ?_ ?_) ?_) ?_) ?_) ?_) ?_
  refine append_basic (append_basic (append_basic (append_basic (append_basic ?_ ?_) ?_) ?_) ?_) ?_
  · exact one_basic Basic.broadcast
  · exact cons_basic (wait_basic (by decide)) (expect_basic (by decide))
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact cons_basic (wait_basic (by decide)) (expect_basic (by decide))
  · exact stats_basic (.inr rfl) hi (by decide) (by decide)
  · exact cons_basic (wait_basic (by decide)) (expect_basic (by decide))
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact tensor_basic h hi (by decide)
  · exact cons_basic (wait_basic (by decide)) (expect_basic (by decide))
  · exact stats_basic (.inl rfl) hi (by decide) (by decide)
  · exact expect_basic (by decide)
  · exact tensor_basic h hi (by decide)

theorem step_basic (h : Active D t) (loop : i+1 < work D t) :
    ∀ a ∈ step D t i, Basic D t a := by
  have hn := advance loop
  have hi : firstTile D t + i < D.c.tiles := by omega
  dsimp only [step]
  refine append_basic (append_basic (append_basic (append_basic (append_basic (append_basic ?_ ?_) ?_) ?_) ?_) ?_) ?_
  refine append_basic (append_basic (append_basic (append_basic (append_basic (append_basic ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact cons_basic (wait_basic (by decide)) (cons_basic (wait_basic (by decide)) (expect_basic (by decide)))
  · exact tensor_basic h hi (by decide)
  · exact cons_basic (wait_basic (by decide)) (cons_basic (wait_basic (by decide)) (expect_basic (by decide)))
  · exact tensor_basic h hn (by decide)
  · exact tensor_basic h hn (by decide)
  · exact cons_basic (wait_basic (by decide)) (cons_basic Basic.fence (expect_basic (by decide)))
  · exact stats_basic (.inr rfl) hn (by decide) (by decide)
  · exact cons_basic (wait_basic (by decide)) (cons_basic (wait_basic (by decide)) (expect_basic (by decide)))
  · exact tensor_basic h hn (by decide)
  · exact tensor_basic h hn (by decide)
  · exact tensor_basic h hn (by decide)
  · exact cons_basic (wait_basic (by decide)) (cons_basic Basic.fence (expect_basic (by decide)))
  · exact stats_basic (.inl rfl) hn (by decide) (by decide)

theorem drain_basic (h : Active D t) : ∀ a ∈ drain D t i, Basic D t a := by
  have := first_lt h
  have hi : D.c.tiles-1 < D.c.tiles := by omega
  unfold drain
  refine append_basic (append_basic (append_basic ?_ ?_) ?_) ?_
  · exact cons_basic (wait_basic (by decide)) (cons_basic (wait_basic (by decide)) (expect_basic (by decide)))
  · exact tensor_basic h hi (by decide)
  · unfold wake witness
    refine cons_basic (wait_basic (by decide)) (cons_basic (wait_basic (by decide)) ?_)
    exact picked_basic (one_basic (Basic.signal (by decide)))
  · unfold waits
    refine cons_basic (wait_basic (by decide)) ?_
    refine cons_basic (wait_basic (by decide)) ?_
    refine cons_basic (wait_basic (by decide)) ?_
    refine cons_basic (wait_basic (by decide)) ?_
    exact one_basic (wait_basic (by decide))

theorem basic (h : Active D t) (a : Act) (ha : a ∈ program D t) : Basic D t a := by
  unfold program at ha
  obtain ha|ha := List.mem_append.mp ha
  · exact start_basic h a ha
  obtain ha|ha := List.mem_append.mp ha
  · unfold actions at ha
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
    rw [List.mem_range'_1] at hi
    exact step_basic h (i:=i) (by omega) a ha
  exact drain_basic h a ha

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.basic
