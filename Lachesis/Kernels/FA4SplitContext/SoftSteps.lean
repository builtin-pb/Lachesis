import Kernels.FA4SplitContext.SoftLaterLoad
import Kernels.FA4SplitContext.SoftIntro
import Kernels.FA4SplitContext.SoftStats

/-! # Forward softmax, one iteration

A single set of witnesses justifies simultaneously the packed weights,
the base and denominator, and (after the opening block) the scale sent
to the rescaling warp.
-/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 1300000
open Front Flow Prepare Tile Partial Partial.Read
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n i j k prev top : Nat} {B : Block c} {D : Transcript}
  {tail : List (Entry Location)}

def openBlock (f : Launched) (t : S.Thread) (D : Transcript) (i k : Nat) :=
  ready t i k ++
  retrieve t D 0 2407 0 ::
  retrieve t D 0 2409 1 ::
  fenceAt 2647 .tcBefore ::
  arrive64 t 2648 ::
  (stores f t D 0 2861 ++ [readFlag t 2893 208 (i+k)])

def moreBlock (f : Launched) (t : S.Thread) (D : Transcript) (i k j : Nat) :=
  again t k j ++
  retrieve t D (j+1) 2967 0 ::
  retrieve t D (j+1) 2985 1 ::
  correction t D j ::
  fenceAt 3016 .tcBefore ::
  arrive64 t 3017 ::
  (stores f t D (j+1) 3198 ++ [readFlag t 3229 208 (i+(k+j+1))])

theorem open_step (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : ∀ peak sum, peak < 2^32 → sum < 2^32 →
      D.done factor (high c B.b B.s) (c.nk B.b) 0 peak sum →
      Walk (S.prog.env t) n 2959 (m+10) ((2538,sum)::(2185,peak)::first B t.2.2.val i k) tail) :
    Walk (S.prog.env t) (n+556) 2403 m (ticketBank B t.2.2.val i k)
      (openBlock f t D i k ++ tail) := by
  have code := Tile.text H ht
  simp only [openBlock,List.append_assoc,List.cons_append,List.nil_append]
  refine intro_first H ht hw ?_
  refine first_load H ht hw ?_
  refine opening H ht fun x peak ref eq greatest center room => ?_
  refine first_bar H ht rfl ?_
  refine first_form_walk code eq (fun _ _ => score_small _ _ _ _ _)
    fun g shift shifted formed => ?_
  refine first_stores H ht hw fun written => ?_
  refine first_sum code formed.fit fun sum complete fit => ?_
  exact next peak sum room fit <|
    Transcript.begin_ ⟨greatest,ref,center,shifted⟩ (formed.saved written) complete

theorem more_step (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (old : top < 2^32)
    (done : D.done factor (high c B.b B.s) (c.nk B.b) j top prev)
    (next : ∀ peak sum, peak < 2^32 → sum < 2^32 →
      D.done factor (high c B.b B.s) (c.nk B.b) (j+1) peak sum →
      Walk (S.prog.env t) n 3299 (m+10) ((2538,sum)::(2185,peak)::rest B t.2.2.val i k j)
        tail) :
    Walk (S.prog.env t) (n+334) 2965 m (advance B t.2.2.val i k j top prev)
      (moreBlock f t D i k j ++ tail) := by
  have code := Tile.text H ht
  simp only [moreBlock,List.append_assoc,List.cons_append,List.nil_append]
  refine intro_later H ht hw ?_
  refine later_load H ht hw old fun x peak ref α eq center room fits => ?_
  refine later_bar H ht hw fits fun scale => ?_
  refine next_form_walk code eq fun g shift shifted formed => ?_
  refine later_stores H ht hw fun written => ?_
  refine later_sum code formed.fit fun sum complete fit => ?_
  apply next peak sum room fit
  have values := formed.saved written
  have step := center.moves shifted
  rw [scale] at step complete
  apply Transcript.advance (p:=fun i => g (P 3086 i)) (r:=shift) done _ _ complete
  · rw [show D.score (high c B.b B.s) (c.nk B.b) (j+1) = D.raw (j+1) by
          funext u; simp [Transcript.score]]
    exact step
  simpa [Transcript.score] using values

end Lachesis.FA4SplitContext.Soft
