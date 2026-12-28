import Kernels.FA4SplitContext.W15Reached

/-! # The record of a blocked scheduler lane -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Exec
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {σ : Stall c S p f a} {b : σ.E} {i j k l m n pc stop : Nat} {live : Bool}
  {xs : List (Entry Location)} {z : State} {x : Entry Location} {r : Record}
  {P : Combine.Path σ.H t xs z n}
  {o : Access Location Empty .thread}

private theorem obstructed
    (ev : σ.X.ev b = .own t (t,i) k (.acc o)) (wait : σ.X.WaitsAt σ.D b) :
    o.op.blocks = true := by
  have yes := wait.2.1
  obtain ⟨_,op⟩ := o
  rw [blocks,acc?,ev] at yes
  cases op with
  | read _ use _ => cases use <;> exact yes
  | rmw _ _ use _ =>
    cases use with
    | none => exact yes
    | some use => cases use <;> exact yes
  | _ => exact yes

theorem waiting_action (A : Track σ.H t live stop xs)
    (good : Exact P) (rnd : σ.Round 1) (ht : t.1.val = 1)
    (ready : Adjusting σ t) (wait : σ.Waiting t b) :
    ∃ i j x r k, ∃ l : Nat, ∃ o : Access Location Empty .thread,
      Combine.Point P i j ∧ xs[j]? = some x ∧
      x.shape (meetings (xs.take j)) r ∧ Gate t live x ∧
      (σ.H.runs t)[i]? = some r ∧ σ.X.ev b = .own t (t,i) k (.acc o) ∧
      (r.own[k]?).bind (·[l]?) = some (Ev.acc o) ∧ o.op.blocks ∧
      6 ≤ meetings (xs.take j) ∧ Track.Seen σ.H t xs j := by
  obtain ⟨i,k,l,y,ev,raw⟩ := wait_pos wait
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw

  have le : i ≤ P.pre.length := by
    by_contra! lt
    have no := good (fun _ h => stage_before wait.1 ev lt h)
    rw [P.steps_eq,no,List.append_nil,List.getElem?_eq_none lt.le] at hr
    contradiction
  obtain ⟨j,x,point,hx,shape⟩ :=
    Combine.at_point P le hr (by rintro rfl; simp at hit)
  obtain ⟨u,v,earlier⟩ := ready t rfl rfl rfl
  have before := adjust_progress rnd ht ready earlier wait ev raw
  have sends : ∃ ins, Ev.meet ((S.prog.env t).meet full 5) ⟨180,0⟩ ins ∈ v.own.flatten := by
    obtain ⟨s,q,pc,hm,rfl|⟨rfl,_⟩⟩ := earlier.shape
    all_goals
      refine ⟨q.ins,?_⟩
      simp [syncEvs,meetEv,pc,hm,StepOut.fail]
  have rank := A.separated ht P earlier.at_ sends before le point hx
  have block := wait.1.2.1
  cases y with
  | acc a =>
    exact ⟨i,j,x,r,k,l,a,point,hx,shape,A.gate hx rank,hr,ev,hit,
      obstructed ev wait.1,rank,Track.before_seen point (fun _ lt _ h => stage_before wait.1 ev lt h)⟩
  | _ => simp [blocks,acc?,ev] at block

theorem exchange_wait {v : Nat → Nat}
    (wait : σ.Waiting t b)
    (shape : (exchange (S.prog.env t) pc v).shape m r)
    (hr : (σ.H.runs t)[i]? = some r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?) = some (Ev.acc o)) (block : o.op.blocks) :
    Joined σ.H t m ∧ ∃ w, σ.X.ev b = .own t (t,i) 1
      (.acc ⟨[(S.prog.env t).meet full m],.read .weak
       (.wait (.reached ((S.prog.env t).peers full))) w⟩) := by
  obtain ⟨s,u,_,rfl,step⟩ := shape
  have data : (∃ w, (r.own[0]?).bind (·[1]?) = some
      (Ev.acc ⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none w⟩)) ∧
      k=1 ∧ ∃ w, o = ⟨[(S.prog.env t).meet full s.meets],.read .weak
        (.wait (.reached ((S.prog.env t).peers full))) w⟩ := by
    rcases step with rfl|⟨rfl,_⟩|⟨rfl,_⟩
    all_goals
      rcases k with _|_|_|k <;> rcases l with _|_|l <;>
        simp [StepOut.fail,syncEvs,meetEv] at hit
    all_goals subst o
    all_goals first | contradiction | exact ⟨⟨u.own 0,rfl⟩,rfl,_,rfl⟩

  obtain ⟨⟨w,posted⟩,rfl,p,rfl⟩ := data
  obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (m:=i) (n:=0) (j:=1)
    (y:=.acc ⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none w⟩)
    (.inr ⟨rfl,by decide⟩) (by
      change ownAt σ.H.runs t i _ _ = _
      rw [ownAt,hr]
      exact posted)
  exact ⟨⟨e,_,_,_,_,he⟩,p,ev⟩

theorem parity_wait {fp : List Location} {odd : Bool}
    (shape : (Tile.observe pc fp odd).shape m r)
    (hr : (σ.H.runs t)[i]? = some r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?) = some (Ev.acc o)) (block : o.op.blocks) :
    ∃ v y, σ.X.ev b = .own t (t,i) 1
      (.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity odd)) v⟩) ∧
      ownAt σ.H.runs t i 0 0 = some
      (.acc ⟨fp,.read (.strong .relaxed .cta) (.test (.parity odd)) y⟩) := by
  obtain ⟨y,v,rfl⟩ := shape
  rcases k with _|_|k <;> cases l <;> simp at hit
  · subst o; contradiction
  subst o
  exact ⟨v,y,ev,by rw [ownAt,hr]; rfl⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.waiting_action
