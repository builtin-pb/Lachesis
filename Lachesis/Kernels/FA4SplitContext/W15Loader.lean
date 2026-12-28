import Kernels.FA4SplitContext.W15Sites
import Kernels.FA4SplitContext.W15Path
import Kernels.FA4SplitContext.MapFront

/-! # The loader shares the scheduler's first prefix scan

Here the register adjustment reports warp 14, the election copies the
TMA descriptor only on one lane, and the warp barrier counts as a new
meeting. The idle and live continuations first differ at ordinal 15. -/

namespace Lachesis.FA4SplitContext.W15.Loader
open Front Flow Prepare
open Dispatch (Location)

def visit (c : Call) (d : Option Nat) (m : Nat) : OfferAt :=
  if m < 6 then opening 14 m
  else if m = 6 then (758,fun _ => 0)
  else if m = 7 then (774,fun _ => 0)
  else if m = 8 then (786,Tile.endpoints c 0)
  else if m < 15 then round 808 4 (c.contribution 0) (m-9)
  else match d with
    | none => (1354,fun _ => 0)
    | some b =>
      if m = 15 then (910,fun i => ind (i < b))
      else if m = 16 ∧ b ≠ 0 then (917,Tile.scanned (c.contribution 0))
      else if m = 16 + (if b = 0 then 0 else 1) then (922,Tile.pairs c 0)
      else (923,Tile.counts c 0)

def plan (c : Call) (d : Option Nat) : Table where
  site m := (visit c d m).1
  value m := (visit c d m).2

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : Table} {m n pc b j : Nat} {es : List (Entry Location)}
  {d : Option Nat} {D' : Nat → List Location} {z : State}

theorem seeded : Role H t K m (Tile.seed pc D' b j) := by
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl
  simp

theorem fenceAt {kind} : Role H t K m (Tile.fenceAt pc kind) := by
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl
  simp

variable (F : Frame H) (D : Domains H) (ht : t.1.val = 1)
include ht

theorem pair : Role H t K m (Tile.inPair pc (Tile.paramWord t) (f.ℓ.arg 11) j) := by
  refine .plain rfl ?_ ?_
  · rintro _ ⟨_,_,rfl⟩; simp
  rintro i m r _ ⟨v,w,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  obtain ⟨y,ey⟩ := seen (k:=0) (j:=1) rfl
  have len : 11 < S.launches[t.1].d.params.length := by rw [Tile.second H ht,Tile.kernel H]; exact (by decide : 11 < 26)
  have arg : S.launches[t.1].d.params[11]? = some (argVar S.launches[t.1].d 11) := by
    simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]
  rw [H.param_load arg ev,H.param_load arg ey]
  simp only [Tile.second H ht]
  rfl

theorem copy (winner : Fin 32) :
    Script H t (plan c d) 7 6
      (Tile.prepareSlot (S.prog.env t) (Tile.paramWord t) D' (f.ℓ.arg 11) winner) := by
  refine .step (.shfl rfl rfl) ?_
  split
  · repeat' first | exact Script.nil | refine Script.step (pair ht) ?_ | refine Script.step seeded ?_
  exact .nil

theorem start :
    Script H t (plan c d) 7 0 (Tile.loaderStart c p f t) := by
  unfold Tile.loaderStart
  rw [← List.cons_append,← List.cons_append]
  refine ((W15.start H ht).append (prologue H (w:=14) ?_ ?_)).append (copy ht _)
  all_goals intro i hi; interval_cases i <;> rfl

include F D

theorem initial :
    Script H t (plan c d) 15 0 (Tile.Loader.opening c p f t) := by
  refine (start ht).append ?_
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .step (.warp rfl rfl) (.step fenceAt ?_)
  refine (scans F D ht (m:=8) (b:=0) .loader rfl rfl).append ?_
  refine .load (fixed H ht (.inl ⟨rfl,rfl⟩)) ?_
  exact .step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl)
    (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))))

theorem idle :
    Script H t (plan c none) 16 0 (Tile.Loader.resting c p f t) := by
  refine (initial F D ht).append ?_
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .observe (.observe (.observe (.observe (.observe (.observe (.step (.shfl rfl rfl) ?_))))))
  split
  · refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) .leave
    rintro _ ⟨_,rfl⟩
    simp
  exact .leave

theorem live :
    Script H t (plan c (some b)) (16+(if b=0 then 0 else 1)+2) 0 (Tile.Loader.working c p f t b) := by
  refine (initial F D ht).append ?_
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .load (fixed H ht (.inl ⟨rfl,rfl⟩)) ?_
  refine .step (.shfl rfl rfl) ?_
  refine Script.append (n:=16+(if b=0 then 0 else 1)) ?_ ?_
  · cases b
    · exact .nil
    exact .load (fixed H ht (.inl ⟨rfl,rfl⟩)) (.step (.shfl rfl rfl) .nil)
  refine .load (fixed H ht (.inr (.inr ⟨rfl,rfl⟩))) ?_
  refine .load (fixed H ht (.inr (.inl ⟨rfl,rfl⟩))) ?_
  refine .load (fixed H ht (.inl ⟨rfl,rfl⟩)) ?_
  cases b <;> exact .step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)

end Lachesis.FA4SplitContext.W15.Loader

#print axioms Lachesis.FA4SplitContext.W15.Loader.idle
#print axioms Lachesis.FA4SplitContext.W15.Loader.live
