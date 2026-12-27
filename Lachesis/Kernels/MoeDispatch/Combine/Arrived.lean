import Kernels.MoeDispatch.Combine.Rounds
import Kernels.MoeDispatch.Combine.Order
import Kernels.MoeDispatch.Observed

/-! # Every lane was present at the ballot

Use the row barrier to bring the offers of warp zero into the run.
The issued-steps relation then determines every bit of the mask. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t u : S.Thread} {route : Router} {R : Replay H route}

structure Arrived (R : Replay H route) (t : S.Thread) : Prop where
  active : Combine.active (S:=S) t C
  through : rowsStep (S:=S) t (forThread (S:=S) route t) < (R.view t).cut
  seen : ∃ i k x e, rowsStep (S:=S) t (forThread (S:=S) route t) ≤ i ∧
    H.X.ev e = .own t (t,i) k x

def Block (R : Replay H route) (t : S.Thread) : Prop :=
  ∀ u : S.Thread, u.1 = t.1 → u.2.1.val = t.2.1.val → Arrived R u

theorem Block.other (all : Block R t)
    (hk : u.1 = t.1) (hx : u.2.1.val = t.2.1.val) : Block R u :=
  fun v id eq => all v (id.trans hk) (eq.trans hx)

theorem Replay.Through.arrived (early : R.Through) (hc : t.1.val/8%6 = 5)
    {i k : Nat} {e : H.E} {x : Ev Location}
    (ev : H.X.ev e = .own t (t,i) k x)
    (hn : active (S:=S) t C)
    (cut : rowsStep (S:=S) t (forThread (S:=S) route t) < (R.view t).cut)
    (late : rowsStep (S:=S) t (forThread (S:=S) route t) < i)
    (ordinary : H.X.tcgen05 e = false := by simp [tcgen05, *]) : Block R t := by
  intro u hk hx
  have hu : u.1.val/8%6 = 5 := by rw [hk,hc]
  have live : active (S:=S) u C := by unfold active; rw [hk]; exact hn
  obtain ⟨b,hb,tag,_⟩ := H.prior_arrival ev hk hx
    ((R.path t hc).after_rows hn cut late) ordinary
  obtain ⟨n,_,bar,num,v,at_⟩ := H.bar_arrival t hb
  have reaches := early hu at_
  have lt : rowsStep (S:=S) u (forThread (S:=S) route u) ≤ n := by
    by_contra! before
    have below := reaches.elim id (fun h => before.trans h.2)
    have first := (R.path u hu).before_rows live below before bar
    rw [first] at below num
    rw [(R.path u hu).initial_zero below] at num
    omega
  exact ⟨live,reaches.elim (fun h => lt.trans_lt h) And.right,n,2,_,b,lt,at_⟩

set_option maxRecDepth 6000 in
theorem first_warp (H : History S C) (t : S.Thread) (hc : t.1.val/8%6 = 5) {i : Nat}
    (hi : i < 32) :
    ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val = i := by
  refine ⟨⟨t.1,t.2.1,⟨i,?_⟩⟩,rfl,rfl,rfl⟩
  rw [H.contract.call,hc]
  change i < 256
  omega

theorem Arrived.vote (ha : Arrived R t) (hc : t.1.val/8%6 = 5) (hw : t.2.2.val < 32) :
    ownAt H.runs t (voteStep (S:=S) t) 0 0 =
      some (.meet ((S.prog.env t).meet full 1)
        ⟨Site.combineVote,ind ((forThread (S:=S) route t).active t.2.2.val)⟩
        (R.path t hc).data.vote.ins) := by
  have bound := (vote_lt_rows (S:=S) t _ hw).trans ha.through
  rw [ownAt,(R.view t).agree _ bound,((R.path t hc).voted ha.active hw).2]
  rfl

theorem Block.votes (all : Block R t) (hc : t.1.val/8%6 = 5)
    (hw : t.2.2.val < 32) :
    Votes (forThread (S:=S) route t) (R.path t hc).data.vote := by
  intro i
  have here := (all t rfl rfl).vote hc hw
  obtain ⟨u,hk,hx,hi⟩ := first_warp H t hc i.isLt
  have hu : u.1.val/8%6 = 5 := by rw [hk,hc]
  have small : u.2.2.val < 32 := by rw [hi]; exact i.isLt
  have peer := (all u hk hx).vote hu small
  have at_lane : (S.prog.env u).lane = i := by
    apply Fin.ext
    simp only [Env.lane,History.env_tid,hi,Nat.mod_eq_of_lt i.isLt]
  have same : (S.prog.env u).meet full 1 = (S.prog.env t).meet full 1 := by
    rw [History.meet,History.meet,congrArg Fin.val hk,hx,Nat.div_eq_of_lt small,Nat.div_eq_of_lt hw]
  have eq : forThread (S:=S) route u = forThread (S:=S) route t := by
    unfold forThread; rw [congrArg Fin.val hk,hx]
  rw [same] at peer
  have seen := (H.issued.2.1 t _ _ _ _ _ _ here i _).mpr ⟨u,_,_,_,_,peer,at_lane⟩
  rw [seen,eq,hi]
  by_cases live : (forThread (S:=S) route t).active i.val <;> simp [ind,live]

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Block.votes
