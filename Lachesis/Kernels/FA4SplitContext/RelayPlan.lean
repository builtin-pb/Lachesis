import Kernels.FA4SplitContext.RelayVisit
import Kernels.FA4SplitContext.W15Results

/-! # Warp 13's offers through its first full wait -/
namespace Lachesis.FA4SplitContext.W15.Relay
open Front Flow Prepare
open Dispatch (Location)
open Tile.Relay (setup active scan choices)

def visit (c : Call) (b m : Nat) : OfferAt :=
  if m < 6 then opening 13 m
  else if m = 6 then (200,Tile.endpoints c 0)
  else if m < 13 then round 222 4 (c.contribution 0) (m-7)
  else if m = 13 then (318,fun i => ind (i < b))
  else if m = 14 ∧ b ≠ 0 then (324,Tile.scanned (c.contribution 0))
  else if m = 14 + (if b = 0 then 0 else 1) then (327,Tile.pairs c 0)
  else (328,Tile.counts c 0)

def plan (c : Call) (b : Nat) : Table where
  site m := (visit c b m).1
  value m := (visit c b m).2

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b : Nat}
  (F : Frame H) (D : Domains H) (ht : t.1.val = 1)
include F D ht

theorem initial :
    Script H t (plan c b) 13 0 (setup c p f t) := by
  refine Script.append (n:=6) ?_ ?_
  · simp only [Tile.Relay.opening,Tile.startup,Tile.firstSteps,show ¬13=0 by decide,
      ↓reduceIte,List.append_assoc,List.cons_append]
    rw [← List.cons_append]
    refine (W15.start H ht).append (prologue H (w:=13) ?_ ?_)
    all_goals intro i hi; interval_cases i <;> rfl
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine (scans F D ht (m:=6) (b:=0) .relay rfl rfl).append ?_
  refine .load (fixed H ht (.inl ⟨rfl,rfl⟩)) ?_
  exact .step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl)
    (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))))

noncomputable def listening (c : Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  setup c p f t ++ (Tile.Relay.choices (S.prog.env t) c (Tile.params t) b ++
    [Tile.observe 358 (Tile.shared t.2.1.val 2368 8) false])

theorem hear :
    Script H t (plan c b) (16+(if b=0 then 0 else 1)) 0 (listening c p f t b) := by
  refine (initial F D ht).append ?_
  refine Script.append (n:=16+(if b=0 then 0 else 1)) ?_ (.observe .nil)
  refine .step (.shfl rfl rfl) ?_
  cases b
  · exact .load (fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil))
  exact .step (.shfl rfl rfl) (.load (fixed H ht (.inr (.inr ⟨rfl,rfl⟩)))
    (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))

end Lachesis.FA4SplitContext.W15.Relay
#print axioms Lachesis.FA4SplitContext.W15.Relay.hear
