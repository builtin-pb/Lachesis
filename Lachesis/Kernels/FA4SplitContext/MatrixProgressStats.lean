import Kernels.FA4SplitContext.MatrixProgressRelease
import Kernels.FA4SplitContext.MatrixProgressWait

/-! # Final two statistics and the pass to the accumulator consumer -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix
namespace Bank
variable (A : Bank σ t B)
include A

theorem statistics (hu : h<2)
    (scores : Scores σ.H t.2.1.val h (Soft.size B))
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.outIndex σ.H v h)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.outIndex σ.H v h+5) := by
  let n := turns c B.b B.s+1
  have eq (v : S.Thread) : B.slotAt σ.H v n h = B.outIndex σ.H v h+1 := by
    unfold n
    rw [Block.slotAt,if_neg (by omega),if_neg (by omega)]
  have first : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.slotAt σ.H v n h) := by
    refine R.chunk A.active (ys:=fun v => [Tile.release (4035+606*h)
      (shared v.2.1.val (if h=0 then 216 else 112) 8)]) (fun _ l => A.quotas l)
      ?_ (fun v _ => eq v) (by intros;rfl) ?_
    · intro v _
      obtain ⟨tail,ds⟩ := B.out_drop σ.H v hu
      rw [ds]
      exact ⟨_,rfl⟩
    intro v _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,Local.arrive,and_true]
  have next := A.advance_gate hu (j:=n) (by unfold n;omega) (fun i b _ => scores i b) first
  let info (v : S.Thread) := (stats (S.prog.env v) v.2.1.val v.2.2.val h (B.finals σ.H v h)).drop 2
  refine next.chunk A.active (ys:=fun v => (info v).take 3) (fun _ l => A.quotas l)
    ?_ ?_ (by intros;rfl) ?_
  · intro v _
    obtain ⟨tail,ds⟩ := B.out_drop σ.H v hu
    rw [eq,Nat.add_assoc,←List.drop_drop,ds]
    exact ⟨_,rfl⟩
  · intro v _
    rw [eq];rfl
  intro v _
  change ∀ y ∈ [Prepare.read (4037+609*h) (shared v.2.1.val (Corr.Fix.shift v.2.2.val h) 4)
      (B.finals σ.H v h).total,
    Prepare.read (4038+609*h) (shared v.2.1.val (Corr.Fix.shift v.2.2.val h+1024) 4)
      (B.finals σ.H v h).ref,
    Tile.release (4039+609*h) (shared v.2.1.val (208+8*h) 8)], Local (S.prog.env v) y
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,Local.arrive,
    Local.load,and_true]

theorem final_ack (hu : h<2)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.outIndex σ.H v h+5)) :
    Returned σ.H t.2.1.val h (Soft.size B+1) := by
  have len := A.size
  refine A.answered hu (by omega) R ?_
  intro v _ i hi
  have last : B.ackAt σ.H v (Soft.size B) h=B.outIndex σ.H v h+4 := by
    rw [Block.ackAt,if_pos len.symm]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
  · rw [eq,last];omega
  have edge := ack_sorted (H:=σ.H) (B:=B) (t:=v) hu lt (by omega)
  rw [last] at edge
  omega

theorem consume (hu : h<2) (paid : ∃ e, Overlay.Signal σ.H t.2.1.val h e)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.outIndex σ.H v h+5)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.outIndex σ.H v h+6) := by
  refine R.observe (pc:=4044+609*h) (o:=160+8*h) (odd:=false) ?_
    (fun _ lane _ _ wait test => A.mature hu paid lane wait test)
  intro v _
  obtain ⟨tail,ds⟩ := B.out_drop σ.H v hu
  rw [←List.getElem?_drop,ds]
  rfl

end Bank
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
