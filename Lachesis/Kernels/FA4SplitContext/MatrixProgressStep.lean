import Kernels.FA4SplitContext.MatrixProgressRelease
import Kernels.FA4SplitContext.MatrixProgressLead

/-! # The correction ballot and the optional sweep over the eight accumulator slices -/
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

private theorem local_step {F : Nat → Factors} :
    ∀ y ∈ (one t F h).drop 1, Local (S.prog.env t) y := by
  simp only [Corr.Fix.one,Corr.Fix.stage,Corr.Fix.signal,List.cons_append,List.drop_succ_cons,List.drop_zero,
    List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Local.arrive,Local.load,Local.meeting,and_true,true_and]
  split
  · simp
  simp only [sweep,slab,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,Local.fence,Local.tcDone,Local.tc,Local.scaled,
    and_true,true_and]

private theorem reduce_sweep {z tid b : Nat} {e : Env Reg Location} {g : Nat → Nat → Nat} :
    meetings (sweep e z tid h b g)=18 := by
  have work (j : Nat) : meetings (slab e z tid h j b (g j))=2 := rfl
  have cons (y : Entry Location) (xs : List (Entry Location)) : meetings (y::xs) = y.meets+meetings xs :=
    by rw [meetings,List.map_cons,List.sum_cons];rfl
  simp only [sweep,W15.meetings_append,work,cons];rfl

private theorem step_count {F : Nat → Factors} :
    meetings ((one t F h).drop 1) = if (F h).mask h=0 then 1 else 19 := by
  simp only [Corr.Fix.one,Corr.Fix.stage,List.cons_append,List.drop_succ_cons,List.drop_zero]
  have cons (y : Entry Location) (xs : List (Entry Location)) : meetings (y::xs) = y.meets+meetings xs :=
    by rw [meetings,List.map_cons,List.sum_cons];rfl
  rw [cons,cons,W15.meetings_append]
  by_cases zero : (F h).mask h=0
  · rw [if_pos zero,if_pos zero];rfl
  rw [if_neg zero,if_neg zero,reduce_sweep];rfl

private theorem equal_step {F G : Nat → Factors} (eq : (F h).factor=(G h).factor) :
    meetings ((one t F h).drop 1) = meetings ((one u G h).drop 1) := by
  have bits : (F h).need = (G h).need := by funext i;simp only [Factors.need,eq]
  rw [step_count,step_count]
  have masks : (F h).mask h=(G h).mask h := by rw [Factors.mask,Factors.mask,bits]
  rw [masks]

namespace Bank
variable (A : Bank σ t B)
include A

theorem start (scores : ∀ h < 2, Scores σ.H t.2.1.val h 1) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.cursor σ.H 0 v) := by
  have first := A.advance_gate (h:=0) (by decide) (by omega)
    (fun i _ le => scores 0 (by decide) i (by omega)) A.first
  have later : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.slotAt σ.H v 0 1) := by
    refine first.chunk A.active (ys:=fun v => [release 3557 (shared v.2.1.val 208 8)])
      (fun _ l => A.quotas l) ?_ ?_ (by intros;rfl) ?_
    · intro v _
      obtain ⟨tail,eq⟩ := B.front_drop σ.H v
      simp only [Block.slotAt,↓reduceIte,mul_zero,Nat.add_zero,←List.drop_drop,eq]
      exact ⟨_,rfl⟩
    · intro v _
      simp [Block.slotAt]
    intro v _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,Local.arrive,and_true]
  refine (A.advance_gate (h:=1) (by decide) (by omega)
    (fun i _ le => scores 1 (by decide) i (by omega)) later).same ?_
  intro v _
  simp [Block.slotAt,Block.first_cursor]

theorem phase (hu : h<2) (hj : j < turns c B.b B.s)
    (scores : Scores σ.H t.2.1.val h (j+2))
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.cursor σ.H (2*j+h) v)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.cursor σ.H (2*j+h+1) v) := by
  have eq (v : S.Thread) : B.slotAt σ.H v (j+1) h = B.cursor σ.H (2*j+h) v := by
    rw [Block.slotAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  have next := A.advance_gate hu (j:=j+1) (by omega) (fun i _ le => scores i (by omega))
    (R.same (fun v _ => (eq v).symm))
  let r := turns c B.b B.s-1-j
  refine next.chunk A.active (ys:=fun v => (one v (B.factors σ.H v r) h).drop 1)
    (fun _ l => A.quotas l) ?_ ?_ ?_ (fun _ _ => local_step)
  · intro v _
    obtain ⟨tail,ds⟩ := B.phase_drop σ.H v hj hu
    rw [eq,←List.drop_drop,ds]
    exact ⟨tail,rfl⟩
  · intro v _
    have count := B.advance σ.H v r hu
    rw [show B.roundIndex r h = 2*j+h by unfold Block.roundIndex r;omega] at count
    rw [eq,List.length_drop]
    have len : 0 < (one v (B.factors σ.H v r) h).length := by
      simp [Corr.Fix.one,Corr.Fix.stage]
    omega
  intro v u hv hw hx w
  exact equal_step (B.factors_common σ.H r h (hv.launch.trans hw.launch.symm) hx w)

theorem pair (hj : j < turns c B.b B.s)
    (scores : ∀ h < 2, Scores σ.H t.2.1.val h (j+2))
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.cursor σ.H (2*j) v)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.cursor σ.H (2*(j+1)) v) := by
  rw [show 2*(j+1)=2*j+1+1 by omega]
  exact A.phase (h:=1) (by decide) hj (scores 1 (by decide))
    (A.phase (h:=0) (by decide) hj (scores 0 (by decide)) R)

end Bank
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
