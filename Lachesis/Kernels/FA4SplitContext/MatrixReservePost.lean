import Kernels.FA4SplitContext.MatrixReserve

/-! # The two posts of the allocating lane at the seventh meeting -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}
  {i j k l n : Nat} {b : σ.E} {r : Record}

theorem reserved (ht : t.1.val=1) (hr : (H.runs t)[i]?=some r)
    (hs : (initialGrant t).shape 6 r) (ok : (initialGrant t).reply r)
    (vis : H.Visible t i r) :
    Posted H t 0 ∧ (t.2.2.val=384 → Posted H t 5) := by
  obtain ⟨s,u,d,rest,_,m,grantOk,rfl⟩ := collective_done hs ok
  constructor
  · obtain ⟨e,ev⟩ := vis (k:=0) (j:=1) rfl
    exact ⟨e,_,u.own 0,by rw [← m]; exact ev⟩
  intro lead
  unfold grant at grantOk
  simp only [if_pos ((leads H ht).mpr (by omega))] at grantOk
  obtain ⟨_,_,restEq⟩ := Option.bind_eq_some_iff.mp grantOk
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp restEq
  cases eq
  obtain ⟨e,ev⟩ := vis (k:=5) (j:=0) rfl
  exact ⟨e,_,u.own 5,by rw [← m]; exact ev⟩

theorem prior_post {o : Access Location Empty .thread} {v}
    (wait : σ.Waiting t b)
    (hr : (σ.H.runs t)[i]?=some r)
    (ev : σ.X.ev b = .own t (t,i) k (.acc o)) (lt : j < k)
    (at_ : (r.own[j]?).bind (·[l]?)=some (Ev.acc ⟨[(S.prog.env t).meet full 6],
      .rmw .weak .rendezvousArrive none v⟩)) :
    Posted σ.H t j := by
  obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (m:=i) (n:=j) (j:=l)
    (y:=.acc ⟨[(S.prog.env t).meet full 6],.rmw .weak .rendezvousArrive none v⟩)
    (.inr ⟨rfl,lt⟩) (by
      change ownAt σ.H.runs t i _ _ = _
      rw [ownAt,hr]
      exact at_)
  exact ⟨_,_,_,he⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.reserved
