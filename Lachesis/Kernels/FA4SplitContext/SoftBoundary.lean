import Kernels.FA4SplitContext.SoftAdvance
import Kernels.FA4SplitContext.StartAdvance

/-! # The pending record of a softmax lane follows startup -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {σ : Stall c S p f a}
  {xs : List (Entry Location)} {i j k n m : Nat}
  {b : σ.E} {o : Access Location Empty .thread}

private theorem blocking (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (wait : σ.X.WaitsAt σ.D b) : o.op.blocks = true := by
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

theorem pending_record (run : Corr.Fix.FitsRun σ.H t xs n)
    (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b) :
    ∃ z, ∃ P : Combine.Path σ.H t xs z n, ∃ i j x, ∃ r : Record, ∃ k l : Nat, ∃ o : Access Location Empty .thread,
      Combine.Point P i j ∧ xs[j]?=some x ∧ (Tile.startup c f t (t.2.2.val/32)).length ≤ j ∧
      Prefix σ.H t xs j ∧ x.shape (meetings (xs.take j)) r ∧
      (σ.H.runs t)[i]?=some r ∧ σ.X.ev b = .own t (t,i) k (.acc o) ∧
      (r.own[k]?).bind (·[l]?)=some (Ev.acc o) ∧
      o.op.blocks := by
  obtain ⟨z,P,ok⟩ := run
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
  obtain ⟨w,hw,⟨A⟩⟩ := Tile.startup_reached rnd ht wait ev
  have after_ := Tile.Start.prior_actions A (fun _ h => Tile.startup_active h) hw pt
  have pre : Prefix σ.H t xs j :=
    ⟨_,_,P,_,pt.through le_rfl,fun _ lt _ h => W15.stage_before wait.1 ev lt h⟩
  have block := wait.1.2.1
  cases y with
  | acc o => exact ⟨_,P,i,j,x,r,k,l,o,pt,hx,after_,pre,shape,hr,ev,hit,blocking ev wait.1⟩
  | _ => simp [blocks,acc?,ev] at block

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.pending_record
