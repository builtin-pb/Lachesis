import Kernels.FA4SplitContext.SoftOrderElection

/-! # Locate the release in a prefix of a non-elected lane

An arrival heard by the elected lane identifies its sender's meeting
number. At number eight in a turn the only instruction besides the
warp meeting is a fence, which contains no offer. This recovers both
the release semantics and the completed prefix up to that fence. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k d n : Nat} {t s : S.Thread}
  {z : State} {P : Combine.Path H t (trace p f t B (actual H t B)) z n}
  {e q : H.E} {v : Val} {offer : Offer} {ins : Offers}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem peer_index (H : History c S p f a) (ht : t.1.val=1) (hj : j<size B)
    (rank : ordinal t B j + 8 =
      meetings ((trace p f t B (actual H t B)).take d)) :
    d=atBlock p f t B j+14 ∨ d=atBlock p f t B j+15 := by
  let xs := trace p f t B (actual H t B)
  have low : atBlock p f t B j+13 < d := by
    by_contra! early
    have le := meetings_mono xs early
    have count : meetings (xs.take (atBlock p f t B j+13))=ordinal t B j+7 := by
      unfold xs
      rw [List.take_add,W15.meetings_append,block_rank H ht hj.le,
        strip hj (le_trans (by decide : 13 ≤ 18) width_le)]
      cases j <;> rfl
    rw [count] at le
    exact ((rank.trans_le le).not_gt (by omega)).elim
  have high : d ≤ atBlock p f t B j+15 := by
    by_contra! late
    have le := W15.before_meet (Book.warp_site (D:=actual H t B) hj (p:=p) (f:=f)) late
    rw [Book.warp_rank H ht hj,←rank] at le
    exact (Nat.not_succ_le_self _ le).elim
  omega

private theorem ordered_offer {env : Env Reg Location} {pc m : Nat}
    {sm : Strength (Rd × Wr)} {r : Record} {l : Location}
    (shape : (warpSync env pc).shape m r)
    (mem : Ev.acc ⟨[l],.rmw sm .rendezvousArrive none v⟩ ∈ r.own.flatten) :
    sm=.strong (.relaxed,.release) .cta := by
  obtain ⟨s,y,_,_,rfl|⟨rfl,_⟩⟩ := shape <;> simp [syncEvs,StepOut.fail,meetEv] at mem
  exact mem.2.1

private theorem assigned {K : W15.Table} {xs : List (Entry Location)}
    {Q : Combine.Path H t xs z n} {m : Nat} {r : Record} {y : Entry Location}
    (table : Guide Q K 0 0 xs) (get : xs[d]?=some y)
    (shape : y.shape (meetings (xs.take d)) r)
    (mem : Ev.meet ((S.prog.env t).meet full m) offer ins ∈ r.own.flatten) :
    m=meetings (xs.take d) := by
  have rule := table get
  simp only [Nat.zero_add] at rule
  exact (rule.predict _ shape _ _ _ mem).1

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 8192 in
theorem peer_sent (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (N : Numeric H) (U : H.Units)
    (ok : Combine.Checked P (trace p f t B (actual H t B)).length)
    (ht : t.1.val=1) (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (hj : j<size B) {sm}
    (arrival : H.X.ev e = .own t (t,i) k
      (.acc ⟨[(S.prog.env t).meet full (ordinal t B j+8)],
        .rmw sm .rendezvousArrive none v⟩))
    (sent : ownAt H.runs t i k 0 =
      some (.meet ((S.prog.env t).meet full (ordinal t B j+8)) offer ins)) :
    Combine.Point P i (atBlock p f t B j+15) ∧ sm=.strong (.relaxed,.release) .cta := by
  obtain ⟨r,hr,off⟩ := Option.bind_eq_some_iff.mp (id sent)
  have mem : Ev.meet ((S.prog.env t).meet full (ordinal t B j+8)) offer ins ∈ r.own.flatten := by
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp off
    exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  obtain ⟨d,y,pt,get,shape⟩ := Combine.at_point P (ok.seen arrival) hr
    (by rintro rfl; simp at mem)
  have rank := assigned (guide F D G R N U ht (live_of_owner H owner) P) get shape mem
  rcases peer_index H ht hj rank with rfl|rfl
  · obtain rfl := pt.shape (Book.store_fence hj (k:=1) (by decide)) hr
    simp at mem
  refine ⟨pt,ordered_offer (pt.shape (Book.warp_site hj) hr)
    (l:=(S.prog.env t).meet full (ordinal t B j+8)) (v:=v) ?_⟩
  obtain ⟨_,b,eq,access⟩ := H.own arrival
  cases eq
  rw [ownAt,hr,Option.bind_some] at access
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp access
  exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hb⟩

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.peer_sent
