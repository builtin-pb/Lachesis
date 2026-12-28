import Kernels.FA4SplitContext.StartPhase
import Kernels.FA4SplitContext.W15Waiting

/-! # A pending setup instruction has posted its warp arrival -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}

variable {σ : Stall c S p f a} {b : σ.E} {y : Ev Location} {o : Access Location Empty .thread}

private theorem pending_op (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y) : ∃ d : Access Location Empty .thread,
      y = .acc d ∧ d.op.blocks = true := by
  have yes := wait.1.2.1
  cases y with
  | acc o =>
    refine ⟨o,rfl,?_⟩
    obtain ⟨_,op⟩ := o
    rw [blocks,acc?,ev] at yes
    cases op with
    | read _ use _ => cases use <;> exact yes
    | rmw _ _ use _ =>
      cases use with
      | none => exact yes
      | some use => cases use <;> exact yes
    | _ => exact yes
  | _ => simp [blocks,acc?,ev] at yes

private theorem relevant (s : Site t x) (shape : x.shape m r)
    (hit : (r.own[k]?).bind (·[l]?) = some (.acc o)) (block : o.op.blocks) :
    (∃ pc v, x = exchange (S.prog.env t) pc v) ∨
    (∃ pc, x = barrier (S.prog.env t) pc ∧ (pc=161 ∨ pc=177)) := by
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  have mem := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  cases s with
  | sync => exact .inl ⟨_,_,rfl⟩
  | cta p => exact .inr ⟨_,rfl,p⟩
  | first | fence | cut => cases shape; simp at mem
  | init => cases shape; simp at mem; subst o; contradiction
  | load => obtain ⟨_,rfl⟩ := shape; simp at mem; subst o; contradiction
  | twin =>
    obtain ⟨_,_,rfl⟩ := shape
    simp at mem
    rcases mem with rfl|rfl <;> contradiction

def WaitingFor (σ : Stall c S p f a) (t : S.Thread) (b : σ.E) (i m : Nat)
    (x : Entry Location) :=
  W15.Joined σ.H t m ∧
  ((∃ v, σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],
    .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩)) ∨
   (∃ pc v y, x = barrier (S.prog.env t) pc ∧ (pc=161 ∨ pc=177) ∧
      σ.X.ev b = .own t (t,i) 3 y ∧
      (σ.H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m pc v)))

theorem pending (ht : t.1.val=1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y) (s : Site t x) (shape : x.shape m r)
    (hr : (σ.H.runs t)[i]? = some r)
    (hit : (r.own[k]?).bind (·[l]?) = some y) :
    x.meets = 1 ∧ WaitingFor σ t b i m x := by
  obtain ⟨op,rfl,h⟩ := pending_op wait ev
  rcases relevant s shape hit h with ⟨pc,v,rfl⟩|⟨pc,rfl,p⟩
  · obtain ⟨joined,done⟩ := W15.exchange_wait wait shape hr ev hit h
    exact ⟨rfl,joined,.inl done⟩
  refine ⟨rfl,?_⟩
  obtain ⟨s,u,hs,rfl,step⟩ := shape
  rcases step with rfl|⟨rfl,_⟩
  · have phase : (k=1 ∧ ∃ v, op = ⟨[(S.prog.env t).meet full s.meets],
        .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩) ∨ k=3 := by
      rcases k with _|_|_|_|k <;> rcases l with _|_|l <;>
        simp [syncEvs,meetEv,barEvs] at hit
      all_goals subst op
      all_goals first | contradiction | exact .inl ⟨rfl,_,rfl⟩ | exact .inr rfl
    have nk : 0 < k := by rcases phase with ⟨rfl,_⟩|rfl <;> decide
    obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (m:=i) (n:=0) (j:=1)
      (y:=.acc ⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none (u.own 0)⟩)
      (.inr ⟨rfl,nk⟩) (by change ownAt σ.H.runs _ _ _ _ = _; rw [ownAt,hr];rfl)
    refine ⟨⟨_,_,_,_,_,he⟩,?_⟩
    rcases phase with ⟨rfl,_,rfl⟩|rfl
    · exact .inl ⟨_,ev⟩
    exact .inr ⟨_,u,_,rfl,p,ev,hr.trans (congrArg some (record σ.H ht s u hs rfl))⟩
  rcases k with _|_|k <;> cases l <;> simp [StepOut.fail,meetEv] at hit

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.pending
