import Kernels.FA4SplitContext.CorrFeedPost
import Kernels.FA4SplitContext.SoftFeedReuse
import Kernels.FA4SplitContext.SoftBell

/-! # A later correction release proves receipt of the preceding accumulator
Inside the loop a named wait requires a softmax lane to have received the
next score. Its commit follows the preceding matrix receipt. At the last
release there is no such next score, so use the final accumulator wait. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Exec Ring2
open Corr.Fix (Block turns)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Fin 4}
  {e w q : H.E} {x i j u n : Nat} {st : State} {y : Ev Dispatch.Location}
  {P : Combine.Path H t (Block.itinerary H B t) st n}

theorem score_at_gate (C : Certified H) (hu : u<2) (owner : c.owner B.b (256*B.m) B.h B.s=x)
    (hj : j<size B) (sent : Link.arrives H x u g j 0 e) :
    ∃ q, Take H x u (j+1) q .score ∧ H.X.Before q e ∧ H.X.BasePath q e := by
  obtain ⟨s,k,v,who,rfl,seat,idx,post⟩ := sent
  have lane : Link.Lane x u s := by
    rcases who with a|a
    · exact a
    rw [Link.seat,if_pos a.group] at seat
    omega
  obtain ⟨hs,rfl,rfl⟩ := lane
  have hw : s.2.2.val<256 := by omega
  obtain ⟨_,_,ok⟩ := C.active hs hw B owner
  have pos := (extent B H.contract).1
  obtain ⟨_,pt⟩ := post.at_position (Link.indexed_bar _) ok (Link.gates hs hw pos) idx
  obtain ⟨l,lt,q,v,seq,Q⟩ := prior_score hw post.event pt hj
    (by unfold scoreAt gateAt; split_ifs <;> omega)
  exact ⟨q,.soft ⟨hs,rfl,rfl⟩ rfl ⟨l,v,seq,Q⟩,Link.earlier_wait post.event lt Q,
    (CausalPo.ordinary (H.po Q.event post.event (.inl lt)) (by rw [tcgen05,Q.event]; rfl)
      (by rw [tcgen05,post.event]; rfl)).base⟩

theorem before_credit (C : Certified H) (hu : u<2) (A : (Link.plan H x u).Rules H.X)
    (owner : c.owner B.b (256*B.m) B.h B.s=x)
    (lane : Link.Lane x 2 t) (hj : j<turns c B.b B.s)
    (ev : H.X.ev e=.own t (t,i) 0 y)
    (pt : Combine.Point P i (Block.lowerAt H B t u (j+1))) :
    ∃ q, Take H x u (j+2) q .score ∧ H.X.Before q e := by
  obtain ⟨ht,rfl,hw⟩ := lane
  obtain ⟨r,wait,edge⟩ := Link.earlier_slot ht hw hu ev pt (by omega)
    (B.lower_after H t hj hu)
  have got := ((A.good H.ok r).wait (w:=some (Link.sub t)) (m:=j+2) wait).reached
  obtain ⟨s,sent,before,_⟩ := got (j+1) (by omega) 0 (by change 0<64; decide)
  obtain ⟨q,take,h,_⟩ := score_at_gate C hu owner
    (j:=j+1) (by change j < size B - 1 at hj; omega) sent
  exact ⟨q,take,h.trans (before.trans edge)⟩

theorem end_credit (hu : u<2) (T : Terminal H x u)
    (owner : c.owner B.b (256*B.m) B.h B.s=x)
    (lane : Link.Lane x 2 t)
    (ev : H.X.ev e=.own t (t,i) 0 y)
    (pt : Combine.Point P i (Block.lowerAt H B t u (turns c B.b B.s+1))) :
    ∃ q, Received H x u .lower (turns c B.b B.s) q ∧ H.X.Before q e := by
  rw [Block.lowerAt,if_neg (by omega),if_neg (by omega)] at pt
  obtain ⟨lt,_,hr,⟨_,v,rfl⟩,_⟩ := pt.prior
    (B.before_last H t hu) (B.final_wait_get H t hu)
  obtain ⟨r,done⟩ := Link.earlier_stage (k:=1) ev (.inl lt) hr rfl
  obtain ⟨q,got,early⟩ := T owner lane (by rw [← lane.cta]; exact done)
  exact ⟨q,got,early.trans (Link.earlier_wait ev lt done)⟩

theorem recycled (F : Frame H) (C : Certified H) (R : Corr.Fix.Certified H)
    (hu : u<2) (M : Driver H x u) (T : Terminal H x u) : Recycled H x u := by
  intro t j e lane sent past
  obtain ⟨i,v,seq,Q⟩ := sent
  have ht := lane.launch
  have hw := lane.group
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  swap
  · obtain ⟨_,_,ok⟩ := R.idle ht hw idle
    have lt := (Q.at_position (Link.indexed_update _) ok
      (Corr.Fix.Feed.standby_numbers t c p f hu) seq).1
    omega
  obtain ⟨B,own⟩ := live_block H live
  have owner := own.trans lane.cta
  obtain ⟨_,P,ok⟩ := R.active ht hw B own
  obtain ⟨bound,pos⟩ := Q.at_position (Link.indexed_update _) ok
    (Corr.Fix.Feed.numbers H B t hu) seq
  rcases (show j ≤ turns c B.b B.s by omega).eq_or_lt with last|loop
  · subst j
    exact end_credit hu T owner lane Q.event pos
  obtain ⟨q,take,edge⟩ := before_credit C hu (Link.exchange_rules F C R x hu)
    owner lane loop Q.event pos
  obtain ⟨a,s,prev,_⟩ := past .score (j+2) q take edge (j+1) (Nat.lt_succ_self _) 0
    (by rw [Port.slots]; exact Nat.zero_lt_succ 0)
  change Offer _ _ _ _ _ _ _ at s
  cases s with
  | commit _ update =>
    obtain ⟨b,got,early⟩ := M.prior update .lower (by intro h; cases h)
    exact ⟨b,got,early.trans (prev.trans edge)⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.recycled
