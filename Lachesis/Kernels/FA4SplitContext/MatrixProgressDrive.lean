import Kernels.FA4SplitContext.MatrixProgressFront
import Kernels.FA4SplitContext.MatrixProgressPoint

/-! # The shared matrix schedule for a live ticket -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

structure Drive (σ : Stall c S p f a) (B : Block c) (t : S.Thread) where
  main : Reader σ.H B t
  bank : Bank σ t B
  feed : Supply σ

def Awake (σ : Stall c S p f a) (t : S.Thread) (B : Block c) (m : Nat) :=
  ∀ ⦃u j⦄, MatrixLane t.2.1.val u → Pending σ u (working c p f u B.b) j →
    shift c B.b + m ≤ meetings ((working c p f u B.b).take j)

def Clear (σ : Stall c S p f a) (t : S.Thread) (B : Block c) (m : Nat) :=
  ∀ ⦃u j pc fp odd⦄, MatrixLane t.2.1.val u → Pending σ u (working c p f u B.b) j →
    (working c p f u B.b)[j]?=some (Tile.observe pc fp odd) →
    shift c B.b + m ≤ meetings ((working c p f u B.b).take j)

namespace Drive
variable (A : Drive σ B t)
include A

theorem team : Team σ (MatrixLane t.2.1.val) (fun u => working c p f u B.b) := by
  refine ⟨A.bank.round,fun _ l => l.1,fun _ _ lane hv vx vw =>
    ⟨hv,vx.trans lane.2.1,vw.trans lane.2.2⟩,?_⟩
  intro u hu
  have ticket := σ.H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [A.bank.owner,←hu.2.1] at ticket
  obtain ⟨_,steps⟩ := σ.H.issued.1 u
  obtain ⟨P⟩ := segment (issued_live σ.H hu.1 hu.2.2 B.hb ticket.1 ticket.2.1) steps
  have ok := exact_live σ.frame A.main.domains A.main.setup A.main.receipt hu.1 hu.2.2
    (handles σ.frame _) B.hb ticket.1 ticket.2.1 P
  exact ⟨_,_,P,ok.checked⟩

theorem bounded (lane : MatrixLane t.2.1.val u) :
    Bounded u (working c p f u B.b) j := by
  have ticket := σ.H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [A.bank.owner,←lane.2.1] at ticket
  have plan := live_plan σ.frame A.main.domains A.main.setup A.main.receipt lane.1
    (handles σ.frame _ u lane.1 rfl lane.2.2) B.hb ticket.2.1
  intro d y r m o ins lt get hs mem
  have step := W15.before_meet get lt
  have role := plan.locate get
  rw [Nat.zero_add] at role
  have eq := (role.predict hs mem).1
  cases role with
  | plain _ h | pinned _ h => exact (h _ hs _ _ _ mem).elim
  | speaks one _ _ => omega

theorem length (lane : MatrixLane t.2.1.val u) :
    meetings (working c p f u B.b) = shift c B.b + (cursor (Soft.size B-1)+12) + 3 := by
  have front := count_front σ.frame A.main.domains A.main.receipt lane.1 lane.2.2 B.hb
  have num := (Piece.visit (e:=S.prog.env u) (winner:=Soft.lead f u)
    (x:=u.2.1.val) (n:=Soft.size B-1)).1
  rw [Nat.zero_add] at num
  have len : iterations c u.2.1.val B.b=Soft.size B-1 := by rw [lane.2.1,A.main.turns]
  change meetings (Progress.front c p u B.b ++
    Matrix.visit (S.prog.env u) (Soft.lead f u) u.2.1.val 0 0 (iterations c u.2.1.val B.b) ++
    pickup u.2.1.val c.batch 0 ++ Matrix.close (S.prog.env u) u.2.1.val) = _
  rw [len,W15.meetings_append,W15.meetings_append,W15.meetings_append,front,num]
  rfl

theorem course (lane : MatrixLane t.2.1.val u) :
    ∃ mid, working c p f u B.b = Finish.cmds c u mid ∧ ∀ y ∈ mid, Soft.Pulse (S.prog.env u) y := by
  refine ⟨Finish.reads c p u ++ Matrix.choices (S.prog.env u) c (params u) B.b ++
      offsets c (words c p.ℓ) B.b ++ Matrix.visit (S.prog.env u) (Soft.lead f u)
        u.2.1.val 0 0 (iterations c u.2.1.val B.b) ++ pickup u.2.1.val c.batch 0,?_,?_⟩
  · simp only [working,Matrix.opening,acquire,Finish.cmds,beforeRead,boot,Finish.reads,
      Soft.lead,List.cons_append,List.nil_append,List.append_assoc]
  simp only [List.forall_mem_append,offsets,pickup,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Soft.Pulse.observe,Soft.Pulse.arrive,Soft.Pulse.load,
    Soft.Pulse.twin,true_and,and_true]
  exact ⟨⟨Finish.reads_pulse,Finish.chosen⟩,Finish.body⟩

theorem late (lane : MatrixLane t.2.1.val u)
    (pend : Pending σ u (working c p f u B.b) j) :
    8 ≤ meetings ((working c p f u B.b).take j) ∧
      Finish.Ahead σ.H u (meetings ((working c p f u B.b).take j)) := by
  obtain ⟨mid,eq,pulse⟩ := A.course lane
  rw [eq] at pend ⊢
  obtain ⟨after_,pre,_,_,_,_,_,wait,_,_,get,_,hs,hr,_,_,_,ev,hit,held⟩ := pend
  have lo := Finish.beyond A.bank.round lane.1 lane.2.2
    (allocated A.bank.round A.bank.soft A.bank.corr lane.1) wait hr get after_ hs ev hit held
  exact ⟨(Finish.started_count σ.H lane.1).symm.trans_le (Soft.meetings_mono _ lo),
    Finish.progress pulse lane.1 lo pre⟩

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
