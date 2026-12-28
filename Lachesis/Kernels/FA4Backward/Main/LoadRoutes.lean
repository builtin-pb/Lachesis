import Kernels.FA4Backward.Main.LoadPrepare
import Kernels.FA4Backward.Main.LoadSignals
import Kernels.FA4Backward.Main.LoadState
import Kernels.FA4Backward.Main.LoadTiles

/-! # The three paths through the loader

Each loop pass issues Qᵗ at the preceding query tile before issuing
the next Q, G and statistics. The final Qᵗ and the five drain polls
also occur on the short path where there is a single query tile.
All registers, meeting counts and action lists compose at the same
joins as the decoded branch edges. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

def start (D : Setup S) (t : S.Thread) :=
  let a := firstTile D t
  [Act.broadcast 233 (block t%2)] ++
    (wait t 8 .cluster 1 :: expect D t 243 0 49152) ++
    tensor D t 248 .k a 0 ++ tensor D t 271 .k a 1 ++
    tensor D t 296 .q a 0 ++ tensor D t 319 .q a 1 ++
    (wait t 40 .cta 1 :: expect D t 345 32 512) ++ stats D t 351 .log₂ a 214016 32 ++
    (wait t 24 .cluster 1 :: expect D t 366 16 65536) ++
    tensor D t 371 .v a 0 ++ tensor D t 394 .v a 1 ++
    tensor D t 417 .g a 0 ++ tensor D t 440 .gt a 0 ++ tensor D t 463 .gt a 1 ++
    (wait t 56 .cta 1 :: expect D t 489 48 512) ++ stats D t 495 .dot a 214528 48 ++
    expect D t 508 320 32768 ++ tensor D t 513 .kt a 0

def step (D : Setup S) (t : S.Thread) (i : Nat) :=
  let a := firstTile D t+i
  (wait t 312 .cluster ((i+1)%2) :: wait t 304 .cluster ((i+1)%2) :: expect D t 572 304 16384) ++
    tensor D t 577 .qt a 0 ++
    (wait t 8 .cluster (i%2) :: wait t 0 .cluster (i%2) :: expect D t 594 0 16384) ++
    tensor D t 600 .q (a+1) 0 ++ tensor D t 612 .q (a+1) 1 ++
    (wait t 40 .cta (i%2) :: fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t 627 32 512) ++ stats D t 632 .log₂ (a+1) 214016 32 ++
    (wait t 24 .cluster (i%2) :: wait t 16 .cluster (i%2) :: expect D t 645 16 32768) ++
    tensor D t 650 .g (a+1) 0 ++ tensor D t 662 .gt (a+1) 0 ++ tensor D t 674 .gt (a+1) 1 ++
    (wait t 56 .cta (i%2) :: fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t 689 48 512) ++ stats D t 694 .dot (a+1) 214528 48

def waits (t : S.Thread) (i : Nat) :=
  [wait t 8 .cluster (i%2),wait t 40 .cta (i%2),wait t 312 .cluster ((i+2)%2),
   wait t 24 .cluster (i%2),wait t 56 .cta (i%2)]

def witness (t : S.Thread) : Act := .signal (sharedBytes (block t) 328 8) .cta .release 0

def wake (D : Setup S) (t : S.Thread) (i : Nat) :=
  wait t 0 .cluster (i%2) :: wait t 16 .cluster (i%2) :: picked D t 746 [witness t]

def drain (D : Setup S) (t : S.Thread) (i : Nat) :=
  (wait t 312 .cluster ((i+1)%2) :: wait t 304 .cluster ((i+1)%2) :: expect D t 714 304 16384) ++
    tensor D t 719 .qt (D.c.tiles-1) 0 ++ wake D t i ++ waits t i

theorem wake_span (h : Active D t) (i : Nat) : Span t 744 750 2 2
    (r828 D t i) (r828 D t i) 1 (wake D t i) := by
  intro n m log f done cont
  refine h.poll rfl rfl (localDisp h (p:=0) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=0) (by decide) rfl) rfl ?_
  intro uq
  refine h.poll rfl rfl (localDisp h (p:=16) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=16) (by decide) rfl) rfl ?_
  intro ug
  refine Span.run (n:=n) (Span.pick (j:=750) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · intro n m log f done cont
    refine h.arrive rfl rfl (localDisp h (p:=328) (by decide)) rfl rfl
      (h.shared_mbar (p:=328) (by decide) rfl) (by decide) ?_
    intro u z
    exact Go.sel (by trivial) (cont _)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s861 (h : Active D t) (i : Nat) : Span t 750 756 2 2
    (r828 D t i) (Init.ready D t) 0 (waits t i) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd (i+1)) ?_
  refine h.poll rfl rfl (localDisp h (p:=8) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=8) (by decide) rfl) rfl ?_
  intro u8
  refine h.poll rfl rfl (localDisp h (p:=40) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=40) (by decide) rfl) rfl ?_
  intro u40
  refine h.poll rfl rfl (localDisp h (p:=312) (by decide)) (parity:=(i+2)%2) rfl
    (h.shared_mbar (p:=312) (by decide) rfl) rfl ?_
  intro u312
  refine h.poll rfl rfl (localDisp h (p:=24) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=24) (by decide) rfl) rfl ?_
  intro u24
  refine h.poll rfl rfl (localDisp h (p:=56) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=56) (by decide) rfl) rfl ?_
  intro u56
  exact Go.sel (by trivial) (cont _)

theorem initial (h : Active D t) : Span t 194 541 2 2
    (Init.ready D t) ([(468,0),(467,1),(466,0),(465,ind (work D t = 1))] ++ r613 D t)
    18 (start D t) := by
  have w310 : Span _ _ _ _ _ _ _ _ _ := prepare h
  have w357 : Span _ _ _ _ _ _ _ _ _ := w310.thenDo (s357 h) (by decide) (by decide)
  have w365 : Span _ _ _ _ _ _ _ _ _ := w357.thenDo (s365 h) (by decide) (by decide)
  have w388 : Span _ _ _ _ _ _ _ _ _ := w365.thenDo (s388 h) (by decide) (by decide)
  have w411 : Span _ _ _ _ _ _ _ _ _ := w388.thenDo (s411 h) (by decide) (by decide)
  have w413 : Span _ _ _ _ _ _ _ _ _ := w411.thenDo (s413 h) (by decide) (by decide)
  have w436 : Span _ _ _ _ _ _ _ _ _ := w413.thenDo (s436 h) (by decide) (by decide)
  have w460 : Span _ _ _ _ _ _ _ _ _ := w436.thenDo (s460 h) (by decide) (by decide)
  have w468 : Span _ _ _ _ _ _ _ _ _ := w460.thenDo (s468 h) (by decide) (by decide)
  have w480 : Span _ _ _ _ _ _ _ _ _ := w468.thenDo (s480 h) (by decide) (by decide)
  have w489 : Span _ _ _ _ _ _ _ _ _ := w480.thenDo (s489 h) (by decide) (by decide)
  have w512 : Span _ _ _ _ _ _ _ _ _ := w489.thenDo (s512 h) (by decide) (by decide)
  have w535 : Span _ _ _ _ _ _ _ _ _ := w512.thenDo (s535 h) (by decide) (by decide)
  have w558 : Span _ _ _ _ _ _ _ _ _ := w535.thenDo (s558 h) (by decide) (by decide)
  have w581 : Span _ _ _ _ _ _ _ _ _ := w558.thenDo (s581 h) (by decide) (by decide)
  have w605 : Span _ _ _ _ _ _ _ _ _ := w581.thenDo (s605 h) (by decide) (by decide)
  have w613 : Span _ _ _ _ _ _ _ _ _ := w605.thenDo (s613 h) (by decide) (by decide)
  have w625 : Span _ _ _ _ _ _ _ _ _ := w613.thenDo (s625 h) (by decide) (by decide)
  have w632 : Span _ _ _ _ _ _ _ _ _ := w625.thenDo (s632 h) (by decide) (by decide)
  have w655 : Span _ _ _ _ _ _ _ _ _ := w632.thenDo (s655 h) (by decide) (by decide)
  intro n m log f done cont
  simp only [List.append_nil] at w655
  exact w655 cont

theorem iteration (h : Active D t) (hi : i+1 < work D t) : Span t 569 710 2 2
    (frame D t i i (i+1)) ((610,ind (i+2 ≠ work D t)) :: frame D t (i+1) (i+1) (i+2))
    13 (step D t i) := by
  have w688 : Span _ _ _ _ _ _ _ _ _ := s688 h i
  have w696 : Span _ _ _ _ _ _ _ _ _ := w688.thenDo (s696 h hi) (by decide) (by decide)
  have w709 : Span _ _ _ _ _ _ _ _ _ := w696.thenDo (s709 h i) (by decide) (by decide)
  have w718 : Span _ _ _ _ _ _ _ _ _ := w709.thenDo (s718 h hi) (by decide) (by decide)
  have w719 : Span _ _ _ _ _ _ _ _ _ := w718.thenDo (s719 h hi) (by decide) (by decide)
  have w731 : Span _ _ _ _ _ _ _ _ _ := w719.thenDo (s731 h hi) (by decide) (by decide)
  have w744 : Span _ _ _ _ _ _ _ _ _ := w731.thenDo (s744 h i) (by decide) (by decide)
  have w750 : Span _ _ _ _ _ _ _ _ _ := w744.thenDo (s750 h hi) (by decide) (by decide)
  have w760 : Span _ _ _ _ _ _ _ _ _ := w750.thenDo (s760 h i) (by decide) (by decide)
  have w768 : Span _ _ _ _ _ _ _ _ _ := w760.thenDo (s768 h hi) (by decide) (by decide)
  have w780 : Span _ _ _ _ _ _ _ _ _ := w768.thenDo (s780 h hi) (by decide) (by decide)
  have w792 : Span _ _ _ _ _ _ _ _ _ := w780.thenDo (s792 h hi) (by decide) (by decide)
  have w805 : Span _ _ _ _ _ _ _ _ _ := w792.thenDo (s805 h i) (by decide) (by decide)
  have w811 : Span _ _ _ _ _ _ _ _ _ := w805.thenDo (s811 h hi) (by decide) (by decide)
  have w821 : Span _ _ _ _ _ _ _ _ _ := w811.thenDo (s821 h hi) (by decide) (by decide)
  intro n m log f done cont
  simp only [List.append_nil] at w821
  exact w821 cont

theorem last (h : Active D t) (i : Nat) : Span t 711 756 2 2
    (r828 D t i) (Init.ready D t) 3 (drain D t i) := by
  have w828 : Span _ _ _ _ _ _ _ _ _ := s828 h i
  have w836 : Span _ _ _ _ _ _ _ _ _ := w828.thenDo (s836 h i) (by decide) (by decide)
  have w : Span _ _ _ _ _ _ _ _ _ := w836.thenDo (wake_span h i) (by decide) (by decide)
  intro n m log f done cont
  exact w.thenDo (s861 h i) (by decide) (by decide) cont

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.initial
#print axioms Lachesis.Backward.Main.Load.iteration
#print axioms Lachesis.Backward.Main.Load.last
