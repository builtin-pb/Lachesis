import Kernels.FA4SplitContext.MatrixFinishRoute
import Kernels.FA4SplitContext.MatrixFinishNamed

/-! # By the first barrier, every lane has contributed to the grant -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish

theorem granted (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=12) :
    Granted σ.H t ∧ W15.Joined σ.H t 7 := by
  have seen (u : S.Thread) (hu : u.1.val=1) (uw : u.2.2.val/32=12) :=
    status rnd hu uw (fun _ wait _ _ _ _ ev => room σ rnd hu wait ev)
  have visible (u : S.Thread) (hu : u.1.val=1) (uw : u.2.2.val/32=12) :=
    (seen u hu uw).2.resolve_left (by
      rintro ⟨s,hs,_,sw,no⟩
      exact no (seen s hs (sw.trans uw)).1.joined)
  have ready : Granted σ.H t := by
    obtain ⟨u,hu,hx,tid⟩ := W15.at_lane σ.H ht (l:=384) (by decide)
    exact ⟨fun u hu _ uw => (seen u hu uw).1,u,hu,hx,tid,(visible u hu (by omega)).1 tid⟩
  exact ⟨ready,((visible t ht hw).2.resolve_left (fun h => h ready)).1⟩

private theorem unlocked (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (wait : σ.Waiting t b) (hr : (σ.H.runs t)[i]?=some r)
    (hs : (initialGrant t).shape 6 r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (held : o.op.blocks) : False := by
  have given := (granted rnd ht hw).1
  obtain ⟨_,⟨u,hu,hx,uw,miss⟩|⟨_,miss⟩⟩ := awaiting ht hw wait (rnd.blocked t ht b wait)
    hr hs ev hit held (fun _ _ _ e => room σ rnd ht wait e)
  · exact miss (given.1 u hu hx (uw.trans hw)).joined
  exact miss given

private theorem started (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (full : (Gate.phases σ.H).Filled t.2.1.val 0)
    (wait : σ.Waiting t b) (hr : (σ.H.runs t)[i]?=some r)
    (hs : (named (S.prog.env t) 1363 2 416 true).shape 7 r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (held : o.op.blocks) : False := by
  obtain ⟨_,⟨u,hu,_,uw,miss⟩|⟨s,v,a,pc,hr,arr,test⟩⟩ := named_wait rnd ht wait hr hs ev hit held
  · exact miss (granted rnd hu (uw.trans hw)).2
  have raw : Gate.Hit σ.H t i 0 := ⟨s,v,true,hr,by rw [pc];rfl,fun _ => rfl⟩
  have bar : (S.prog.env t).bar 2 = Gate.loc t.2.1.val := by rw [History.bar,ht];rfl
  rw [bar] at test
  have inc : ownAt σ.H.runs t i 2 0 = some (Gate.inc t.2.1.val (v.own 2)) := by
    rw [ownAt,hr,bar];rfl
  exact Gate.incomplete σ.frame ht wait.1 (rnd.blocked t ht b wait) raw test inc full

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem beyond (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (full : (Gate.phases σ.H).Filled t.2.1.val 0)
    (wait : σ.Waiting t b) (hr : (σ.H.runs t)[i]?=some r)
    (get : (cmds c t xs)[j]?=some y)
    (after_ : (startup c f t (t.2.2.val/32)).length ≤ j)
    (hs : y.shape (meetings ((cmds c t xs).take j)) r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (hit : (r.own[k]?).bind (·[l]?)=some (Ev.acc o)) (held : o.op.blocks) :
    (beforeRead c t).length ≤ j := by
  let base := startup c f t (t.2.2.val/32)
  let set := adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))
  let arg := Prepare.read 1360 (params t 17) c.batch
  let gate := named (S.prog.env t) 1363 2 416 true
  let path := base ++ set :: arg :: initialGrant t :: gate ::
    (xs ++ Matrix.close (S.prog.env t) t.2.1.val)
  let d := base.length
  have eq : beforeRead c t = base ++ [set,arg,initialGrant t,gate] := by
    unfold base
    rw [hw]
    rfl
  rw [show cmds c t xs=path by simp [cmds,eq,path]] at get hs
  rw [eq,List.length_append]
  change d+4≤j
  change d≤j at after_
  have a : path[d]?=some set := by simp [path,d]
  have g : path[d+1]?=some arg := by simp [path,d]
  have h : path[d+2]?=some (initialGrant t) := by simp [path,d]
  have p : path[d+3]?=some gate := by simp [path,d]
  have n0 : meetings (path.take d)=5 := by
    rw [show path.take d = base by simp [path,d]]
    simpa [base,setupCount,hw] using (setup_script σ.H ht (t.2.2.val/32)).total
  have n1 : meetings (path.take (d+1))=6 := by
    rw [List.take_add_one,a,W15.meetings_append,n0]; rfl
  have n2 : meetings (path.take (d+2))=6 := by
    rw [show d+2=d+1+1 by rfl,List.take_add_one,g,W15.meetings_append,n1]; rfl
  have n3 : meetings (path.take (d+3))=7 := by
    rw [show d+3=d+2+1 by rfl,List.take_add_one,h,W15.meetings_append,n2]; rfl
  by_contra! small
  rcases show j=d ∨ j=d+1 ∨ j=d+2 ∨ j=d+3 by omega with rfl|rfl|rfl|rfl
  · rw [← Option.some.inj (a.symm.trans get)] at hs
    rw [n0] at hs
    exact adjusted rnd ht hw.ge wait hs ev hit held
  · rw [← Option.some.inj (g.symm.trans get)] at hs
    obtain ⟨_,rfl⟩ := hs
    cases k <;> cases l <;> simp at hit
    subst o; cases held
  · rw [← Option.some.inj (h.symm.trans get)] at hs
    rw [n2] at hs
    exact unlocked rnd ht hw wait hr hs ev hit held
  rw [← Option.some.inj (p.symm.trans get)] at hs
  rw [n3] at hs
  exact started rnd ht hw full wait hr hs ev hit held

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.beyond
