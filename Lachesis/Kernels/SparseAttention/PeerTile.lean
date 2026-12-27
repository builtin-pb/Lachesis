import Kernels.SparseAttention.PeerRules
import Kernels.SparseAttention.SoftTile

/-! # Softmax tile scratch discipline

The opening pair barrier frees both scalar slots. PC 517 frees
the score slots, and the optional rescale does not use any of them. -/

namespace Lachesis.SparseAttention.Soft.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {p : Permit}
  {r i j x y z h a : Nat} {f : Nat → Nat}

def available (first base : Nat) : Permit
  | .score l => first ≤ l
  | .scalar b => base ≤ b

theorem loop {n : Nat} {step : Nat → Tree → Tree}
    (one : ∀ j < n, ∀ y, Checks t p y → Checks t p (step j y))
    (tail : Checks t p q) : Checks t p ((List.range n).foldr step q) := by
  induction n generalizing q with
  | zero => exact tail
  | succ n ih =>
    rw [List.range_succ,List.foldr_append]
    exact ih (fun i hi => one _ (by omega)) (one n (by omega) _ tail)

private theorem publish (hw : wp t < 4) (tail : Checks t p q) :
    Checks t p (Tree.publishP t f q) := by
  refine fence (loop ?_ tail)
  intro j hj ys hy
  refine awayStore ?_ hy
  intro c o peer xs hx hit
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
  have hu := List.mem_range.mp hu
  have hv := List.mem_range.mp hv
  have pos := (Loc.byte.inj eq).2.2
  unfold PeerByte at peer
  unfold prob Layout.p at pos
  omega

private theorem rescale (tail : Checks t p q) : Checks t p (Tree.rescale t a q) := by
  refine fence (loop ?_ (fence tail))
  intro j _ ys hy
  exact transfer fun _ _ => meeting fun _ _ => remember fun _ =>
    transfer fun _ _ => meeting fun _ _ => hy

private theorem handoff {moves : Bool} (hw : wp t < 4) (tail : Checks t p q) :
    Checks t p (Tree.handoff t i j a moves f q) := by
  have out := fence (f := .proxy (.sp .shared))
    (arrive (c := t.1) (o := 229552) (i := i) (j := t.2.val) (x := 0) tail)
  have cont : Checks t p (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale out
    · exact out
  unfold Tree.handoff Tree.previousPV
  split
  · exact publish hw cont
  · exact wait (publish hw cont)

private theorem packet (hi : i < 8) (tail : Checks t (available (i+1) h) q) :
    Checks t (available i h)
      (Tree.store 16 [smBytesAt t.1 (exchange (peer (wp t)) (ln t) i) 16] [x] q) := by
  refine spend (a := .score i) (fun _ hu => .score hi hu) le_rfl
    (Nat.not_succ_le_self i) ?_ tail
  rintro (_|_) ok
  · exact Nat.le_of_succ_le ok
  · exact ok

private theorem scores (tail : Checks t (available 8 h) q) :
    Checks t (available 0 h) (Tree.softStore t f q) := by
  iterate 8 refine packet (by decide) ?_
  exact meeting fun _ _ => tail

private theorem exchangeScores {next : (Nat → Nat) → Tree}
    (tail : ∀ z, Checks t (available 8 229664) (next z)) :
    Checks t (available 0 h) (Tree.exchangeScores t i next) := by
  refine barrier (z := available 0 229664) ?_ (wait (wait (fence ?_)))
  · rintro (_|_) ok
    · exact .inl ok
    · exact .inr rfl
  unfold Tree.scoreBlocks
  split <;> refine transfer fun _ _ => transfer fun _ _ =>
    meeting fun _ _ => fence (arrive (read fun _ _ => scores ?_))
  all_goals
    iterate 8 refine read fun _ _ => ?_
    exact remember fun _ => arrive (tail _)

private theorem peak {next : Nat → Tree}
    (tail : ∀ z, Checks t (available 8 230176) (next z)) :
    Checks t (available 8 229664) (Tree.softPeak t f next) := by
  refine read fun _ _ => remember fun _ =>
    spend (a := .scalar 229664) (z := available 8 230176)
      (fun _ hu => .scalar (.inl rfl) hu) le_rfl (by decide : ¬230176 ≤ 229664) ?_ (tail _)
  rintro (_|_) ok
  · exact ok
  · exact Nat.le_trans (by decide : 229664 ≤ 230176) ok

private theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (tail : ∀ x y a m, Checks t (available 0 230176) (next x y a m)) :
    Checks t (available 8 230176) (Tree.softCenter t x y z next) := by
  refine barrier (z := available 0 230176) ?_
    (read fun _ _ => remember fun _ => meeting fun _ _ => ?_)
  · rintro (_|_) ok
    · exact .inr rfl
    · exact .inl ok
  dsimp only
  split
  · exact remember fun _ => tail _ _ _ _
  · exact tail _ _ _ _

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem tile {next : Nat → Nat → Nat → Tree} (hw : wp t < 4)
    (tail : ∀ x y z, Checks t (available 0 230176) (next x y z)) :
    Checks t (available 0 h) (Tree.softTile t r i j x y z next) :=
  exchangeScores fun _ => peak fun _ => center fun _ _ _ _ =>
    remember fun _ => handoff hw (tail _ _ _)

end Lachesis.SparseAttention.Soft.Checks
#print axioms Lachesis.SparseAttention.Soft.Checks.tile
