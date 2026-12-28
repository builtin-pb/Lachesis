import Kernels.FA4SplitContext.CopyProgressScript

/-! # The meetings before the first empty-slot test -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t v : S.Thread} {B : Block c}
  {e : Env Reg Location} {winner : Fin 32} {b : Nat} {k : KLaunch} {ls : List Location}

noncomputable def front (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  working c p f t b ++ [read 973 (params t 17) c.batch] ++ offsets c (words c p.ℓ) b ++
    changed (S.prog.env t) (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full))
      (workspace c p.ℓ t.2.1.val 0 128) c f.ℓ b 4294967295

theorem front_length (R : Runner H B t) : (front c p f t B.b).length=Runner.base c p f t B.b := by
  have win := R.lane.editor
  simp only [front,Runner.base,win.2.2.1,win.2.2.2,List.length_append,List.length_cons,List.length_nil]

theorem front_rank (F : Frame H) (D : W15.Domains H) (ht : t.1.val=1) (hb : b<c.batch) :
    meetings (front c p f t b)=startAt b+4 := by
  have rank := (begin_plan (b:=b) (u:=[]) (v:=[]) F D ht).total
  rw [Nat.zero_add] at rank
  have ne : b≠4294967295 := by have := H.contract.batch_le; omega
  rw [front,W15.meetings_append,W15.meetings_append,W15.meetings_append,rank]
  rw [changed,if_neg ne,Loader.group]
  split <;> rfl

theorem Peers.scan : Peers e (loader_scan e c (words c p.ℓ) (params t)) := by
  unfold loader_scan loads fetch requestCount
  dsimp only
  split <;> split <;> simp [Tile.rounds,Scan.pc]

theorem Peers.change : Peers e (changed e winner ls c k b 4294967295) := by
  unfold changed Loader.group
  split_ifs <;> simp [replacements]

set_option maxHeartbeats 1200000 in
theorem front_steps (hw : t.2.2.val/32=14) :
    ∃ tail, front c p f t b=startup c f t (t.2.2.val/32) ++ tail ∧
      Peers (S.prog.env t) tail := by
  let e := S.prog.env t
  let w := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 14 full)
  let slot := prepareSlot e (paramWord t) (fun j => workspace c p.ℓ t.2.1.val (8*j) 8)
    (f.ℓ.arg 11) w
  let left := adjust e 180 (some 1,.wg t.2.1.val (t.2.2.val/128)) :: slot
  have early : loaderStart c p f t=startup c f t (t.2.2.val/32) ++ left := by
    rw [loaderStart,hw]
    simp only [startup,firstSteps,broadcasts,joinInit,prologue,List.cons_append,
      List.append_assoc,List.nil_append]
    rfl
  have init : Peers (S.prog.env t) left := by
    unfold left slot prepareSlot
    split <;> simp [copyMap,inPair,e]
  have pick : Peers (S.prog.env t) (choices e c (params t) b) := by
    unfold choices prior
    split <;> simp [e]
  rw [front,working,opening,early]
  simp only [List.append_assoc]
  exact ⟨_,rfl,by simp [init,Peers.scan,pick,offsets,Peers.change,e]⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.front_steps
