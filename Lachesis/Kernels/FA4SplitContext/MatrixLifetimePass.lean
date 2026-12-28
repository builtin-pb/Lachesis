import Kernels.FA4SplitContext.MatrixLifetimeWait
import Kernels.FA4SplitContext.MatrixLifetimeSource

/-! # The wait and fence of each lane transfer in the issued prefix -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {store : Bool}

def Done (H : History c S p f a) (t : S.Thread) (store : Bool) (k i : Nat) : Prop :=
  ∃ j l, k < j ∧ j < l ∧ l < i ∧
    (∃ w, H.X.ev w = .own t (t,j) 2 (.asyncWait (.tc store))) ∧
    ∃ e, H.X.ev e = .own t (t,l) 0 (.fence .tcBefore)

inductive Passing (H : History c S p f a) (t : S.Thread) (store : Bool) (k i pc : Nat) : Prop where
  | open_ (h : pending store pc)
  | waited {j : Nat} (lo : k < j) (hi : j < i)
      (seen : ∃ w, H.X.ev w = .own t (t,j) 2 (.asyncWait (.tc store))) (h : tail pc)
  | finished (done : Done H t store k i)

theorem fence (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) {kind : Fence}
    (line : lineAt s.pc = (none,.fence kind)) :
    r = ⟨[[.fence kind]],[]⟩ := by
  have here := (decoded_step H ht step).2.1
  rw [line] at here
  have can : Can (S.prog.env t) s (.fence kind) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨u,v,did⟩ := took here rfl (Combine.Control.real step (can.valid here rfl))
  cases did
  rfl

theorem Passing.advance (h : Passing H t store k i s.pc)
    (F : Frame H) (E : W15.Election H) (U : H.Units) (ht : t.1.val=1)
    (lane : t.2.2.val < 384) (step : Next (S.prog.env t) s r z)
    (hr : (H.runs t)[i]? = some r) (vis : H.Visible t i r)
    (lo : k ≤ i) (busy : k = i → r.unit ≠ [])
    (route : follows s.pc (lineAt s.pc) z.pc) (small : z.pc < 5309) :
    Passing H t store k (i+1) z.pc := by
  simp only [follows,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at route
  rcases route with out|⟨⟨⟨_,end_⟩,ld⟩,st⟩
  · omega
  cases h with
  | open_ test =>
    have tr : nextWait s.pc (lineAt s.pc) z.pc store := by cases store <;> assumption
    simp only [nextWait,test,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at tr
    rcases tr with pending'|⟨at_,tail⟩
    · exact .open_ pending'
    obtain ⟨silent,wait⟩ := done_wait F E U ht lane step hr vis (waits at_)
    exact .waited (lo.lt_of_ne (fun eq => busy eq silent)) (Nat.lt_succ_self _) wait tail
  | @waited j kj ji sent inTail =>
    rcases end_ with (bad|tail)|end_
    · simp [inTail] at bad
    · exact .waited kj (by omega) sent tail
    obtain rfl := fence H ht step (fences end_)
    exact .finished ⟨j,i,kj,ji,Nat.lt_succ_self i,sent,vis (k:=0) (j:=0) rfl⟩
  | finished done =>
    obtain ⟨j,l,a,b,c,d⟩ := done
    exact .finished ⟨j,l,a,b,by omega,d⟩

structure Progress (H : History c S p f a) (t : S.Thread) (i : Nat) (s : State) : Prop where
  gate : Gate.Standing H t i s
  start : operated s.pc → ∃ j < i, Begin H t j
  given : t.2.2.val < 384 → ∀ {j}, j < i → 33 ≤ j → ∀ {r}, (H.runs t)[j]? = some r →
    ∀ {store : Bool} {x row col}, Raw r (.issue (if store then .tcSt else .tcLd)) x row col store false →
      Passing H t store j i s.pc

theorem Progress.advance (h : Progress H t i s)
    (F : Frame H) (E : W15.Election H) (U : H.Units) (ht : t.1.val=1)
    (step : Next (S.prog.env t) s r z) (hr : (H.runs t)[i]? = some r)
    (vis : H.Visible t i r) (small : z.pc < 5309) :
    Progress H t (i+1) z := by
  have top := Gate.limit h.gate.body H ht step
  have route := (flow top).2 _ (decoded_step H ht step).2.2.1
  refine ⟨h.gate.advance ht step hr small,?_,?_⟩
  · intro active
    have steps := route
    simp only [follows,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,active,
      Bool.not_true,Bool.false_or] at steps
    rcases steps with out|⟨⟨⟨last,_⟩,_⟩,_⟩
    · omega
    rcases last with early|⟨enter,ok⟩
    · obtain ⟨j,lt,seen⟩ := h.start early
      exact ⟨j,by omega,seen⟩
    obtain ⟨j,lt,hit⟩ := h.gate.past.early (gateOpen.rank ok _)
    exact ⟨i,Nat.lt_succ_self _,j,lt,hit,by rw [hr,fence H ht step (starts enter)]⟩
  intro lane j lt low b rec store x row col raw
  refine Passing.advance ?_ F E U ht lane step hr vis (Nat.le_of_lt_succ lt) ?_ route small
  · rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|prior
    · subst j
      cases Option.some.inj (rec.symm.trans hr)
      obtain ⟨_,⟨_,⟨_,p,_⟩|⟨_,_,_,eq,_⟩⟩,_⟩ := raw.action H ht h.gate.body step
      · exact .open_ p
      cases store <;> cases eq
    exact h.given lane prior low rec raw
  intro eq
  subst j
  cases Option.some.inj (rec.symm.trans hr)
  obtain ⟨_,used,_⟩ := raw.use
  exact List.ne_nil_of_mem used

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.Progress.advance
