import Kernels.FA4SplitContext.CombinePending

/-! # A blocked operation cannot occur after the first bad answer -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {σ : Stall c S p f a} {i j k n : Nat} {z : State} {b : σ.E}
  {xs : List (Entry Location)} {P : Path σ.H t xs z n}
  {r : Record} {y : Ev Location} {o : Access Location Empty .thread}

private theorem obstructed (ev : σ.X.ev b = .own t (t,i) k (.acc o))
    (wait : σ.X.WaitsAt σ.D b) : o.op.blocks = true := by
  have yes := wait.2.1
  obtain ⟨_,op⟩ := o
  rw [Exec.blocks,acc?,ev] at yes
  cases op with
  | read _ use _ => cases use <;> exact yes
  | rmw _ _ use _ =>
    cases use with
    | none => exact yes
    | some use => cases use <;> exact yes
  | _ => exact yes

theorem waiting_site (G : Supply σ.H) (U : σ.H.Units) (q : Route σ.H t n xs)
    (P : Path σ.H t xs z n) (wait : σ.Waiting t b) :
    ∃ i j x r k, ∃ o : Access Location Empty .thread, Point P i j ∧ xs[j]? = some x ∧
      (σ.H.runs t)[i]? = some r ∧ σ.X.ev b = .own t (t,i) k (.acc o) ∧
      x.meets = 1 ∧ Pending t (meetings (xs.take j)) k r o := by
  obtain ⟨u,q',k,y,ev⟩ := blocks_thread wait.1.2.1
  obtain rfl : u=t := by simpa [thOf,ev] using wait.2
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,h,rfl,_,hx⟩ := Prog.own_name hn ev
  obtain ⟨r,hr,step⟩ := Option.bind_eq_some_iff.mp hx
  have le : i ≤ P.pre.length := by
    by_contra! lt
    have post : P.post ≠ [] := by
      intro no
      change (σ.H.runs _)[i]? = some r at hr
      rw [P.steps_eq,no,List.append_nil,List.getElem?_eq_none lt.le] at hr
      contradiction
    obtain ⟨_,_,entry,raw,_⟩ := P.cut post
    apply (q.certify σ.frame G U P raw _).not_gt (List.getElem?_eq_some_iff.mp entry).1
    intro k d x hit
    exact σ.before_wait wait.1 ev (j:=d) (.inl lt) (by
      change ownAt σ.H.runs _ _ _ _ = _
      rw [ownAt,raw]
      exact hit)
  obtain ⟨j,x,point,entry,shape⟩ := at_point P le hr (by rintro rfl; simp at step)
  have block := wait.1.2.1
  cases y with
  | acc a =>
    exact ⟨_,_,_,_,_,_,point,entry,hr,ev,(q.role entry).wait_stage q.third shape step
      (obstructed ev wait.1)⟩
  | _ => simp [Exec.blocks,acc?,ev] at block

end Lachesis.FA4SplitContext.Combine
