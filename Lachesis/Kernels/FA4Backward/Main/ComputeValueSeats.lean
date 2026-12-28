import Kernels.FA4Backward.Main.ComputeValueAcks
import Kernels.FA4Backward.Main.PulseSite

/-! # Both tensor-store publication sequences

Positions within a transfer use actual list lengths. The elected
lane has one additional record at the send site. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Pulse
open Load (statBook stat_exact)
open Load.Feed (prior_get follow_get)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i d k : Nat} {a : Act}

def beforeFlush (D : Setup S) (t : S.Thread) (i d : Nat) :=
  if d = 0 then a1723 t i ++ a1735 t ++ a1769 D t i ++ probActs t
  else probabilities D t i ++ lowActs t i ++ highActs t i

def flushAt (D : Setup S) (t : S.Thread) (i d : Nat) :=
  (statBook D t).baseAt i + (beforeFlush D t i d).length

def crossAt (D : Setup S) (t : S.Thread) (i d : Nat) :=
  flushAt D t i d + 2

def announcement (d : Nat) := if d = 0 then 72 else 88

def publicationActs (D : Setup S) (t : S.Thread) (d : Nat) :=
  if d = 0 then a2358 t ++ signalPair D t 2343 72 else returned D t

theorem at_flush (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (hit : (publicationActs D t d)[k]? = some a) :
    (Main.actions D t)[flushAt D t i d + k]? = some a := by
  rw [flushAt,Nat.add_assoc]
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  change (iteration D t i)[(beforeFlush D t i d).length+k]? = _
  unfold iteration
  unfold publicationActs at hit
  unfold beforeFlush
  split
  next hd =>
    rw [ite_eq_left hd] at hit
    iterate 5 apply prior_get
    unfold probabilities
    apply follow_get
    exact prior_get hit
  next hd =>
    rw [ite_eq_right hd] at hit
    iterate 2 apply prior_get
    exact follow_get hit

theorem flush_position (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (d : Nat) :
    (Main.actions D t)[flushAt D t i d]? =
      some (.tcWait t (if d = 0 then 2338 else 2674) true) := by
  apply at_flush (k:=0) hw hi
  unfold publicationActs
  split <;> rfl

theorem flush_fence (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (d : Nat) :
    (Main.actions D t)[flushAt D t i d+1]? = some (fixed tcBefore) := by
  apply at_flush hw hi
  unfold publicationActs
  split <;> rfl

theorem cross_gate (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    (Main.actions D t)[crossAt D t i 0]? = some (.barrier t 2340 3 256 true) :=
  at_flush (d:=0) (k:=2) hw hi rfl

theorem cross_warp (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    (Main.actions D t)[crossAt D t i 1]? = some (.warpBarrier t 2676) :=
  at_flush (d:=1) (k:=2) hw hi rfl

theorem picked_first (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (d : Nat) :
    (Main.actions D t)[crossAt D t i d + 1]? = some (fixed tcAfter) := by
  rw [crossAt,Nat.add_assoc]
  apply at_flush hw hi
  unfold publicationActs
  split <;> rfl

theorem picked_second (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (d : Nat) :
    (Main.actions D t)[crossAt D t i d + 2]? = some (fixed tcBefore) := by
  rw [crossAt,Nat.add_assoc]
  apply at_flush hw hi
  unfold publicationActs
  split <;> rfl

theorem transmit_at (D : Setup S) (t : S.Thread) (i d k : Nat) :
    sendAt D t (announcement d) i k = crossAt D t i d + 4 := by
  unfold announcement
  split
  next h =>
    simp only [crossAt,flushAt,beforeFlush,h,↓reduceIte]
    change (statBook D t).baseAt i +
        ((a1723 t i ++ a1735 t ++ a1769 D t i ++ probActs t ++ a2358 t).length+1) = _
    simp only [List.length_append,show (a2358 t).length = 5 from rfl]
    omega
  next h =>
    simp only [crossAt,flushAt,beforeFlush,h,↓reduceIte]
    change (statBook D t).baseAt i +
        ((probabilities D t i ++ lowActs t i ++ highActs t i ++ a2697 t).length+1) = _
    simp only [List.length_append,show (a2697 t).length = 5 from rfl]
    omega

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.picked_second
#print axioms Lachesis.Backward.Main.Compute.transmit_at
