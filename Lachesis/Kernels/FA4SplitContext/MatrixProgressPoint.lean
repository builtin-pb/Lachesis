import Kernels.FA4SplitContext.MatrixProgressPeer
import Kernels.FA4SplitContext.MatrixFinishStopped
import Kernels.FA4SplitContext.MatrixProgressSupply

/-! # Pending positions relative to a fixed path, including the elected reader's -/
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
variable {z : State} {P : Combine.Path σ.H t xs z n} {o : Ev Location}

private theorem blocking {o : Access Location Empty .thread}
    (ev : σ.X.ev b=.own t (t,i) k (.acc o)) (wait : σ.X.WaitsAt σ.D b) :
    o.op.blocks=true := by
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

theorem held (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b=.own t (t,i) k o) (pt : Combine.Point P i j) : Pending σ t xs j := by
  obtain ⟨i',k',l,y,ev',raw⟩ := W15.wait_pos wait
  cases ev.symm.trans ev'
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨d,x,pos,get,shape⟩ := Combine.at_point P pt.upper hr (by rintro rfl; simp at hit)
  have equal : d=j := by
    rcases lt_trichotomy d j with lt|eq|gt
    · exact (lt_irrefl _ ((pos.order pt).mpr lt)).elim
    · exact eq
    exact (lt_irrefl _ ((pt.order pos).mpr gt)).elim
  subst d
  obtain ⟨w,hw,⟨A⟩⟩ := startup_reached rnd ht wait ev
  have later := Start.prior_actions A (fun _ h => startup_active h) hw pt
  have pre : Soft.Prefix σ.H t xs j :=
    ⟨_,_,P,_,pt.through le_rfl,fun _ lt _ h => W15.stage_before wait.1 ev lt h⟩
  have block := wait.1.2.1
  cases o with
  | acc a => exact ⟨later,pre,_,_,P,i,b,wait,pt,x,get,r,shape,hr,k,l,a,ev,hit,blocking ev wait.1⟩
  | _ => simp [blocks,acc?,ev] at block

theorem boundary (P : Combine.Path σ.H t xs z n) (ok : Combine.Checked P xs.length)
    (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b) :
    ∃ i j k o, Combine.Point P i j ∧ σ.X.ev b=.own t (t,i) k o ∧ Pending σ t xs j := by
  obtain ⟨i,k,l,y,ev,raw⟩ := W15.wait_pos wait
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  have le : i ≤ P.pre.length := by
    by_contra! lt
    have post : P.post ≠ [] := by
      intro no
      rw [P.steps_eq,no,List.append_nil,List.getElem?_eq_none lt.le] at hr
      contradiction
    obtain ⟨_,_,hx,hg,_⟩ := P.cut post
    exact (ok hg (W15.stage_before wait.1 ev lt hg)).not_gt (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨j,x,pt,hx,shape⟩ := Combine.at_point P le hr (by rintro rfl; simp at hit)
  exact ⟨i,j,k,y,pt,ev,held rnd ht wait ev pt⟩

theorem terminal (P : Combine.Path σ.H t xs z n) (ok : Combine.Checked P xs.length)
    (exit : σ.Finished t) : P.done.length=xs.length := by
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,end_⟩ := σ.H.exit_last ev
  rcases (ok.issued vis).2.2 with ⟨r,v,can⟩|⟨done,_⟩
  · exact (Exited.stuck (end_ (ok.issued vis).2.1.issues) r v can).elim
  have eq := congrArg List.length P.script_eq
  rw [done,List.append_nil] at eq
  exact eq.symm

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
