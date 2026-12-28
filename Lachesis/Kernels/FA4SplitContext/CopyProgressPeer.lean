import Kernels.FA4SplitContext.CopyProgressScript
import Kernels.FA4SplitContext.MatrixProgressWait
import Kernels.FA4SplitContext.W15Lane

/-! # A completed election required an offer from the waiting lane
In particular a test before that election cannot still be pending. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v : S.Thread} {K : W15.Table}
  {j i k m n b d l : Nat} {xs : List (Entry Location)} {y : Ev Location}
  {q : σ.H.E} {z : State} {P : Combine.Path σ.H t xs z n}

private theorem reached (plan : W15.Script σ.H t K b 0 xs) (ht : t.1.val=1)
    (pt : Combine.Point P i j) (ev : σ.H.X.ev q=.own t (t,i) k y)
    (lt : m < meetings (xs.take j)) :
    ∃ e r v sem, σ.H.X.ev e=.own t (t,r) 1 (.acc ⟨[(S.prog.env t).meet full m],
      .read sem (.wait (.reached 32)) v⟩) := by
  obtain ⟨a,x,h,rank,one⟩ := W15.ordinal (fun y mem => by
    obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
    exact (plan.locate get).one) lt
  have pre : a<j := (List.getElem?_eq_some_iff.mp h).1.trans_le (by simp [List.length_take])
  rw [List.getElem?_take_of_lt pre] at h
  rw [List.take_take,Nat.min_eq_left pre.le] at rank
  obtain ⟨small,r,hr,shape,_⟩ := pt.prior pre h
  have role := plan.locate h
  rw [Nat.zero_add] at role
  obtain ⟨_,_,⟨sem,w,hit⟩|⟨rfl,_⟩⟩ := role.report (by omega) shape
  · rw [rank,(Tile.units σ.H ht).1] at hit
    obtain ⟨e,act⟩ := σ.H.visible_before ev small hr hit
    exact ⟨e,_,_,_,act⟩
  have seen := σ.H.visible_before ev small hr
  obtain ⟨e,act⟩ := seen (k:=1) (j:=0) (x:=.fail) rfl
  exact (σ.clean ⟨_,_,_,_,act⟩).elim

theorem joined (plan : W15.Script σ.H t K b 0 xs) (ht : t.1.val=1)
    (pt : Combine.Point P i j) (ev : σ.H.X.ev q=.own t (t,i) k y)
    (hv : v.1.val=1) (same : v.2.1.val=t.2.1.val) (warp : v.2.2.val/32=t.2.2.val/32)
    (lt : m < meetings (xs.take j)) :
    ∃ e i k sm w o ins,
      σ.H.X.ev e = .own v (v,i) k (.acc ⟨[(S.prog.env v).meet full m],
        .rmw sm .rendezvousArrive none w⟩) ∧
      ownAt σ.H.runs v i k 0 = some (.meet ((S.prog.env v).meet full m) o ins) := by
  obtain ⟨_,_,_,_,wait⟩ := reached plan ht pt ev lt
  obtain ⟨u,e,i,k,sm,w,o,ins,hu,hx,hw,ix,arr,mark⟩ :=
    W15.lane_joined σ.H ht wait (S.prog.env v).lane
  have equal : u=v := by
    have num := congrArg Fin.val ix
    rw [Tile.lane,Tile.lane] at num
    exact Combine.same_thread (by omega) (by omega) (by omega)
  subst u
  have loc : (S.prog.env t).meet full m = (S.prog.env v).meet full m := by
    rw [History.meet,History.meet,ht,hv,same,warp]
  rw [loc] at arr mark
  exact ⟨_,_,_,_,_,_,_,arr,mark⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.joined
