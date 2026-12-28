import Kernels.FA4SplitContext.CopyProgressDescent
import Kernels.FA4SplitContext.CopyProgressElection

/-! # A test-free prefix includes the elected payment after its last election -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
open Matrix.Progress (Pending)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {j i k m n : Nat} {x : Entry Location} {b : σ.E}

def Clear (σ : Stall c S p f a) (R : Runner σ.H B t) (m : Nat) :=
  ∀ d< m, ¬Paused σ R d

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

private theorem stalled (R : Runner σ.H B t) (rnd : σ.Round 1) (wait : σ.Waiting t b) :
    ∃ i j k o, Combine.Point R.path i j ∧ σ.X.ev b=.own t (t,i) k o ∧
      Pending σ t (active c p f t B.b) j := by
  obtain ⟨i,k,l,y,ev,raw⟩ := W15.wait_pos wait
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  have le : i ≤ R.path.pre.length := by
    by_contra! lt
    have post : R.path.post ≠ [] := by
      intro no
      rw [R.path.steps_eq,no,List.append_nil,List.getElem?_eq_none lt.le] at hr
      contradiction
    obtain ⟨_,_,hx,hg,_⟩ := R.path.cut post
    exact (R.ok hg (W15.stage_before wait.1 ev lt hg)).not_gt (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨j,x,pt,hx,shape⟩ := Combine.at_point R.path le hr (by rintro rfl; simp at hit)
  obtain ⟨w,hw,⟨A⟩⟩ := startup_reached rnd (main R).launch wait ev
  have later := Start.prior_actions A (fun _ h => startup_active h) hw pt
  have pre : Soft.Prefix σ.H t (active c p f t B.b) j :=
    ⟨_,_,R.path,_,pt.through le_rfl,fun _ lt _ h => W15.stage_before wait.1 ev lt h⟩
  have block := wait.1.2.1
  cases y with
  | acc o => exact ⟨i,j,k,_,pt,ev,later,pre,_,_,R.path,i,b,wait,pt,x,hx,r,shape,hr,
      k,l,o,ev,hit,blocking ev wait.1⟩
  | _ => simp [blocks,acc?,ev] at block

theorem Clear.visible (clear : Clear σ R m) (rnd : σ.Round 1)
    (rank : Rank (active c p f t B.b) (Runner.base c p f t B.b+j) n) (le : n≤ m)
    (get : (Runner.body c p f t B)[j]?=some x)
    (local_ : Peer (S.prog.env t) x) (zero : x.meets=0) :
    R.Point (R.pos j) j ∧ ∃ r : Record, ∃ a, (σ.H.runs t)[R.pos j]?=some r ∧
      x.shape a r ∧ σ.H.Visible t (R.pos j) r := by
  have hit := R.get get
  rcases rnd.peers t (main R).launch with fin|⟨b,wait⟩
  · have lt : Runner.base c p f t B.b+j<R.path.done.length := by
      rw [R.ended fin];exact (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨r,hr,_,shape,_⟩ := Combine.ran R.path lt hit
    obtain ⟨_,_,_,ev⟩ := fin
    exact ⟨.inl ⟨lt,rfl⟩,r,_,hr,shape,History.Present.visible σ.H (σ.H.exit_last ev).1 hr⟩
  obtain ⟨i,l,k,o,pt,ev,pend⟩ := stalled R rnd wait
  have lt : Runner.base c p f t B.b+j<l := by
    rcases lt_trichotomy (Runner.base c p f t B.b+j) l with lt|eq|gt
    · exact lt
    · subst l
      obtain ⟨_,_,_,_,_,_,_,_,_,s,at_,r,hs,hr,g,d,o',_,mem,block⟩ := pend
      cases Option.some.inj (at_.symm.trans hit)
      obtain ⟨st,act,hb⟩ := Option.bind_eq_some_iff.mp mem
      exact (Nat.zero_ne_one (zero.symm.trans (local_.1.active hs _ (List.mem_flatten.mpr
        ⟨st,List.mem_of_getElem? act,List.mem_of_getElem? hb⟩) block))).elim
    obtain ⟨a,ha,bad⟩ := descend rnd (main R) pend
    exact (clear a ((ha.trans_lt (rank.before gt)).trans_le le) bad).elim
  obtain ⟨small,r,hr,shape,_⟩ := pt.prior lt hit
  exact ⟨.inl ⟨lt.trans_le (pt.through le_rfl).1,rfl⟩,r,_,hr,shape,
    W15.stage_before wait.1 ev small hr⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Clear.visible
