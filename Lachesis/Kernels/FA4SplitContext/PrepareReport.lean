import Kernels.FA4SplitContext.PrepareBarrier

/-! # A scheduler meeting either waits for its warp or names a conflict

For a stopped trace the failed record matters. An early failure has a
conflicting offer. A failure after the meeting has a missing operand.
The latter record already contains the wait. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {pc m : Nat} {r : StepOut L} {values : Nat → Nat}

def Compatible (pc : Nat) (values : Nat → Nat) (ins : Offers) : Prop :=
  ∀ j x, ins j = some x → x = ⟨pc,values j⟩

def Report (e : Env Reg L) (m pc : Nat) (values : Nat → Nat) (r : StepOut L) : Prop :=
  let l := e.meet full m
  let o : Offer := ⟨pc,values e.lane⟩
  ∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) ∧
    ((∃ v, (r.own[1]?).bind (·[0]?) = some
      (.acc ⟨[l], .read .weak (.wait (.reached (e.peers full))) v⟩)) ∨
     (r = ⟨[[.meet l o ins],[.fail]],[]⟩ ∧ ¬Compatible pc values ins))

theorem Compatible.site {s : State} {ins : Offers} (h : Compatible pc values ins)
    (hs : s.pc = pc) : MeetOk s ins = true := by
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro j _
  cases hj : ins j with
  | none => rfl
  | some x => simp [h j x hj,hs]

theorem Compatible.arg {ins : Offers} (h : Compatible pc (fun _ => 0) ins) :
    ArgOk 0 ins = true := by
  simp only [ArgOk,Offers.all,List.all_eq_true]
  intro j _
  cases hj : ins j with
  | none => rfl
  | some x => simp [h j x hj]

theorem reported (shape : (exchange env pc values).shape m r) : Report env m pc values r := by
  obtain ⟨s,u,hs,hm,h⟩ := shape
  subst pc m
  refine ⟨u.ins,?_,?_⟩
  · rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,conflict⟩
  · exact .inl ⟨u.own 1,rfl⟩
  · exact .inl ⟨u.own 1,rfl⟩
  · exact .inr ⟨rfl,fun agree => (by decide : true ≠ false) ((agree.site (s:=s) rfl).symm.trans conflict)⟩

theorem reported_bar (shape : (barrier env pc).shape m r) : Report env m pc (fun _ => 0) r := by
  obtain ⟨s,u,hs,hm,h⟩ := shape
  subst pc m
  refine ⟨u.ins,?_,?_⟩
  · rcases h with rfl|⟨rfl,_⟩ <;> rfl
  rcases h with rfl|⟨rfl,conflict⟩
  · exact .inl ⟨u.own 1,rfl⟩
  · refine .inr ⟨rfl,fun agree => ?_⟩
    rw [agree.site (s:=s) rfl,agree.arg] at conflict
    contradiction

theorem exchange_done (shape : (exchange env pc values).shape m r)
    (reply : (exchange env pc values).reply r) :
    ∃ s : State, ∃ u : Told, s.pc = pc ∧ s.meets = m ∧
      r = ⟨syncEvs env s full (values env.lane) false u,[]⟩ := by
  obtain ⟨s,u,hs,hm,h⟩ := shape
  refine ⟨s,u,hs,hm,?_⟩
  rcases h with h|⟨rfl,j,hj⟩|⟨rfl,conflict⟩
  · exact h
  · have got := reply _ _ u.ins rfl j
    rw [hj] at got
    contradiction
  · have got := reply _ _ u.ins rfl
    have ok : Compatible pc values u.ins := fun j _ hj => Option.some.inj (hj.symm.trans (got j))
    exact ((by decide : true ≠ false) ((ok.site hs).symm.trans conflict)).elim

theorem barrier_done (shape : (barrier env pc).shape m r) (reply : (barrier env pc).reply r) :
    ∃ s : State, ∃ u : Told, s.pc = pc ∧ s.meets = m ∧
      r = ⟨syncEvs env s full 0 false u ++
        barEvs (env.bar 0) (0,none) 0 env.ctaSize 1 true (u.own 2) (u.own 3),[]⟩ := by
  obtain ⟨s,u,hs,hm,h⟩ := shape
  refine ⟨s,u,hs,hm,?_⟩
  rcases h with h|⟨rfl,conflict⟩
  · exact h
  have got := reply _ _ u.ins rfl
  have ok : Compatible pc (fun _ => 0) u.ins := fun j _ hj => Option.some.inj (hj.symm.trans (got j))
  rw [ok.site hs,ok.arg] at conflict
  contradiction

end Lachesis.FA4SplitContext.Prepare
