import Kernels.FA4SplitContext.SoftWords
import Kernels.FA4SplitContext.SoftSites
import Kernels.FA4SplitContext.SoftActivity

/-! # The candidate softmax transcript comes from the same issued lane

No assumed denominator, packed probability or scale enters the
certificate. The only remaining data obligation at a tensor load is
that the access returns a defined word. -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {B : Block c} {j i k m u d : Nat} {r : Record}
  {z : State} {n : Nat}

noncomputable def actual (H : History c S p f a) (t : S.Thread) (B : Block c) : Transcript where
  raw j i := readCell (recordAt (H.runs t) (atBlock p f t B j + sourceIndex j (i/32))) (i%32)
  cell j i := writeCell (recordAt (H.runs t) (atBlock p f t B j + storeIndex (i/16))) (i%16)
  scale j := storeWord (recordAt (H.runs t) (atBlock p f t B j + 4)) 0
  total := storeWord (recordAt (H.runs t) (atBlock p f t B (size B))) 0
  fits _ _ := readCell_small _ _

variable {P : Combine.Path H t (trace p f t B (actual H t B)) z n}

theorem actual_load (hj : j < size B) (hu : u < 2)
    (place : Combine.Point P i (atBlock p f t B j + sourceIndex j u))
    (hr : (H.runs t)[i]? = some r)
    (shape : (retrieve t (actual H t B) j (sourcePC j u) u).shape m r)
    (hd : d < 32) :
    (actual H t B).raw j (32*u+d) = readCell r d := by
  have eq := place.record trace_active (loaded hj hu) hr shape
  simp only [actual,show (32*u+d)/32=u by omega,show (32*u+d)%32=d by omega,eq]

theorem actual_store (hj : j < size B) (hu : u < 2)
    (point : Combine.Point P i (atBlock p f t B j + storeIndex u))
    (hr : (H.runs t)[i]? = some r)
    (shape : (place t (actual H t B) j (storePC j u) u).shape m r)
    (hd : d < 16) :
    (actual H t B).cell j (16*u+d) = writeCell r d := by
  have eq := point.record trace_active (written hj hu) hr shape
  simp only [actual,show (16*u+d)/16=u by omega,show (16*u+d)%16=d by omega,eq]

theorem actual_correction (hj : j+1 < size B)
    (point : Combine.Point P i (atBlock p f t B (j+1) + 4))
    (hr : (H.runs t)[i]? = some r)
    (shape : (correction t (actual H t B) j).shape m r) :
    (correction t (actual H t B) j).reply r := by
  have eq := point.record trace_active (corrected hj) hr shape
  obtain ⟨x,_,_,rfl⟩ := shape
  intro y val
  have same : (actual H t B).scale (j+1) = y := Option.some.inj val
  rw [←same]
  simp only [actual,eq]
  rfl

theorem actual_total (pos : 0 < size B)
    (point : Combine.Point P i (atBlock p f t B (size B)))
    (hr : (H.runs t)[i]? = some r)
    (shape : (scalar 3305 (laneWord t 316) (fun _ => True) (some (actual H t B).total)).shape m r) :
    (scalar 3305 (laneWord t 316) (fun _ => True) (some (actual H t B).total)).reply r := by
  have eq := point.record trace_active (denominator pos) hr shape
  obtain ⟨x,_,_,rfl⟩ := shape
  intro y val
  have same : (actual H t B).total = y := Option.some.inj val
  rw [←same]
  simp only [actual,eq]
  rfl

end Lachesis.FA4SplitContext.Soft
