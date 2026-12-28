import Kernels.FA4SplitContext.PrepareReached

/-! # Locating a pending wait at the cut

The wait itself need not be in the admitted graph. Every earlier
record is there, so a path ending at its first unverified answer
cannot end before the pending instruction. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {m n i j k : Nat}
  {x : Entry Location} {y : Ev Location} {r : StepOut Location} {z : State}

theorem bounded_tag (ht : t.1.val = 0) (P : Path H t z)
    (hr : (H.runs t)[i]? = some r) (effect : r ≠ ⟨[],[]⟩) (le : i ≤ P.pre.length) :
    ∃ x m, Marks P i x ∧ x ∈ trace t c p ∧ Role H t m x ∧ x.shape m r ∧ m+x.meets ≤ 11 := by
  obtain ⟨x,_,⟨j,hj,tag⟩,mem,_⟩ := mark P hr effect le
  refine ⟨x,meetings ((trace t c p).take j),⟨j,hj,tag⟩,mem,?_,?_,?_⟩
  · simpa only [Nat.zero_add] using (plan H ht).locate hj
  · rcases tag with ⟨small,rfl⟩|⟨rfl,rfl⟩
    · have h : P.done[j]? = some x := by
        rw [P.script_eq,List.getElem?_append_left small] at hj
        exact hj
      obtain ⟨_,eq,_,shape,_⟩ := action P h
      cases Option.some.inj (eq.symm.trans hr)
      rw [P.script_eq,List.take_append_of_le_length small.le]
      exact shape
    · have ne : P.post ≠ [] := by
        intro bad
        simp [P.steps_eq,bad] at hr
      obtain ⟨_,_,hx,eq,shape,_⟩ := P.cut ne
      cases Option.some.inj (eq.symm.trans hr)
      cases Option.some.inj (hx.symm.trans hj)
      simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length]
      simpa only [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] using shape
  · have count := (plan H ht).count
    have h := List.getElem?_eq_some_iff.mp hj
    rw [← List.take_append_drop j (trace t c p),List.drop_eq_getElem_cons h.1,h.2] at count
    simp only [meetings,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      Nat.zero_add] at count ⊢
    omega

variable (σ : Stall c S p f a) {b : σ.E}

theorem upto_wait (ht : t.1.val=0) (P : Path σ.H t z)
    (wait : σ.X.WaitsAt σ.D b) (ev : σ.X.ev b = .own t (t,i) k y)
    (hr : (σ.H.runs t)[i]? = some r) : i ≤ P.pre.length := by
  by_contra! lt
  obtain ⟨x,q,role,hq,shape,bad⟩ := head_cut P ht lt.le hr
  have total := (plan σ.H ht).count
  rw [P.script_eq,meetings,List.map_append,List.sum_append] at total
  have low : meetings P.done ≤ 11 := by unfold meetings; omega
  have info := (inputs σ.frame).mono low
  apply bad
  apply role.answer ht σ.frame info (selected σ.frame info) hq shape
  intro k j x hx
  exact σ.before_wait wait ev (j:=j) (.inl lt) (by
    change ownAt σ.H.runs _ _ _ _ = _
    rw [ownAt,hq]
    exact hx)

private theorem obstructed {a : Access Location Empty .thread}
    (ev : σ.X.ev b = .own t (t,i) k (.acc a)) (wait : σ.X.WaitsAt σ.D b) :
    a.op.blocks = true := by
  have yes := wait.2.1
  obtain ⟨_,op⟩ := a
  rw [blocks,acc?,ev] at yes
  cases op with
  | read _ use _ => cases use <;> exact yes
  | rmw _ _ use _ =>
    cases use with
    | none => exact yes
    | some use => cases use <;> exact yes
  | _ => exact yes

theorem waiting_site (ht : t.1.val=0) (P : Path σ.H t z) (wait : σ.Waiting t b) :
    ∃ (i k j : Nat) (a : Access Location Empty .thread) (x : Entry Location) (m : Nat) (r : StepOut Location), σ.X.ev b = .own t (t,i) k (.acc a) ∧
      (σ.H.runs t)[i]? = some r ∧ (r.own[k]?).bind (·[j]?) = some (Ev.acc a) ∧
      a.op.blocks = true ∧ Marks P i x ∧ Role σ.H t m x ∧ x.shape m r ∧
      x.meets=1 ∧ m < 11 := by
  obtain ⟨u,q,k,y,ev⟩ := blocks_thread wait.1.2.1
  obtain rfl : u=t := by simpa [thOf,ev] using wait.2
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,_,hx⟩ := Prog.own_name hn ev
  obtain ⟨r,hr,step⟩ := Option.bind_eq_some_iff.mp hx
  have effect : r ≠ ⟨[],[]⟩ := by rintro rfl; simp at step
  obtain ⟨x,m,mark,mem,role,shape,bound⟩ := bounded_tag ht P hr effect (upto_wait σ ht P wait.1 ev hr)
  have block := wait.1.2.1
  cases y with
  | acc a =>
    have active := obstructed σ ev wait.1
    have nonzero : x.meets ≠ 0 := by
      intro zero
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp step
      have no := (quiet mem zero _ _ shape).2 a
        (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
      cases active.symm.trans no
    have := role.one
    exact ⟨_,_,j,a,x,m,r,ev,hr,step,active,mark,role,shape,by omega,by omega⟩
  | _ => simp [blocks,acc?,ev] at block

end Lachesis.FA4SplitContext.Prepare
