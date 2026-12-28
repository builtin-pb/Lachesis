import Kernels.FA4SplitContext.TileDecode
import Kernels.FA4SplitContext.TileMeet

/-! # One publication, then termination

For an active CTA all lanes see 'full', read the third word and arrive
at 'empty'. W15 then drains 'empty'. An idle CTA drains the initial
parity directly. Both skip all of the normalizer and correction code.
-/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {m n : Nat} {B : Nat → Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched} {winner : Fin 32}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (box : Mail e B)

def back (B : Nat → Nat → List L) (batch : Nat) :=
  [observe 735 (B 2368 8) false,read 736 (B 2392 4) batch,release 739 (B 2376 8),
    observe 742 (B 2376 8) false,leave]

def send (e : Env Reg L) (B : Nat → Nat → List L) (batch : Nat) (winner : Fin 32) :=
  observe 727 (B 2376 8) true :: exchange e 728 (fun _ => 0) ::
    ((if winner = e.lane then [written B batch,release 733 (B 2368 8)] else []) ++ back B batch)

include text H box

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem read_back :
    Walk e (n+17) 734 m (message c) (back B c.batch) := by
  refine Go.alu (pc:=734) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine wait (pc:=735) (v:=0) text rfl rfl rfl box.full rfl ?_
  refine get (pc:=736) (v:=c.batch) text rfl rfl rfl box.batch
    (H.batch_le.trans_lt (by decide)) ?_
  refine Go.alu (pc:=737) (w:=0) text rfl rfl rfl rfl rfl (by rw [a_lts,ind_zero (lt_irrefl _)]) ?_
  refine Go.alu (pc:=738) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive (pc:=739) text rfl rfl rfl box.empty rfl rfl (by decide) fun y => ?_
  refine Go.alu (pc:=740) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=741) text rfl rfl rfl rfl ?_
  exact drain (parity:=0) text box rfl rfl rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem end_reply (pick : e.elected full = some winner) :
    Walk e (n+24) 727 m (message c) (send e B c.batch winner) := by
  refine wait (pc:=727) (v:=1) text rfl rfl rfl box.empty rfl ?_
  refine elect (pc:=728) text rfl rfl pick ?_
  refine Go.alu (pc:=729) text rfl rfl rfl rfl rfl ind_not ?_
  by_cases write : winner = e.lane
  · rw [ite_eq_left write,List.cons_append,List.singleton_append]
    refine Go.past (pc:=730) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr write)) ?_
    refine publish (batch:=c.batch) text box (H.batch_le.trans_lt (by decide)) rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=732) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
    refine arrive (pc:=733) text rfl rfl rfl box.full rfl rfl (by decide) fun y => ?_
    refine Go.sel ?_ (read_back text H box)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right write,List.nil_append]
    refine Go.taken (pc:=730) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr write) ?_
    refine Go.sel ?_ (Go.mono (read_back (n:=n) text H box) (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

variable {M : Buffer → Nat → List L} {A : Nat → List L} {x b j : Nat} (G : Layout e c M A)
include G

theorem live (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (hj : j < c.tickets c.batch) (pick : e.elected full = some winner) :
    Walk e 217 370 m (first c e.lane x)
      (visits e c M A b j ++ send e B c.batch winner) :=
  active text H G hb lo hi hj (end_reply (n:=0) text H box pick)

theorem skip (hx : x < c.grid) (ended : c.tickets c.batch ≤ x) :
    Walk e 86 370 m (first c e.lane x)
      (initScan e c M A ++ [observe 742 (B 2376 8) true,leave]) :=
  inactive text H G hx ended (drain (n:=0) (parity:=1) text box rfl rfl rfl)

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.live
#print axioms Lachesis.FA4SplitContext.Tile.skip
