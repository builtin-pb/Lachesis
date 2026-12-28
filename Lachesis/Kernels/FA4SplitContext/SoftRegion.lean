import Kernels.FA4SplitContext.SoftIndex
import Kernels.FA4SplitContext.SoftQuiet

/-! # Only the two statistic words of one's own row can be written

The forward launch's shared transpose starts above both arrays.
The argument needs only a checked prefix through the store.
-/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block StoreFree)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {D : Transcript}
  {j k i m v : Nat} {x : Entry Location} {r : Record}
  {e : H.E} {fp : List Location}

theorem weak_at (pos : 0 < size B)
    (hx : (trace p f t B D)[k]? = some x) (wr : ¬StoreFree x) :
    (∃ j, j+1 < size B ∧ k=atBlock p f t B (j+1)+4 ∧ x=correction t D j) ∨
    (k=atBlock p f t B (size B) ∧ x=scalar 3305 (laneWord t 316) (fun _ => True) (some D.total)) ∨
    (k=atBlock p f t B (size B)+1 ∧ x=scalar 3306 (laneWord t 1340) (reported B D) none) := by
  rcases trace_part pos hx with h|⟨j,hj,d,eq,h⟩|⟨d,eq,h⟩|⟨_,_,h⟩
  · exact (wr (prior_free x h)).elim
  · obtain ⟨u,rfl,rfl,rfl⟩ := turn_free h wr
    exact .inl ⟨u,hj,eq,rfl⟩
  · have lt : d < 3 := (List.getElem?_eq_some_iff.mp h).1
    interval_cases d <;> cases Option.some.inj h
    · exact .inr (.inl ⟨eq,rfl⟩)
    · exact .inr (.inr ⟨eq,rfl⟩)
    exact (wr .bar).elim
  exact (wr (pickup_free x (List.mem_of_getElem? h))).elim

theorem scalar_record {pc : Nat} {l : List Location} {A v'}
    (sh : (scalar pc l A v').shape m r)
    (raw : (r.own[k]?).bind (·[i]?) = some (.acc ⟨fp,.write .weak v⟩)) :
    k=0 ∧ i=0 ∧ fp=l ∧ r = ⟨[[.acc ⟨l,.write .weak v⟩]],[]⟩ ∧ v < 2^32 ∧ A v := by
  obtain ⟨w,lt,ok,rfl⟩ := sh
  cases k <;> cases i <;> simp at raw
  obtain ⟨rfl,rfl⟩ := raw
  exact ⟨rfl,rfl,rfl,rfl,lt,ok⟩

theorem live_block (H : History c S p f a) (live : t.2.1.val < c.tickets c.batch) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s = t.2.1.val := by
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
  exact ⟨⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩,own⟩

theorem Certified.region (C : Certified H) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ off, fp = Tile.shared t.2.1.val off 4 ∧ 316 ≤ off ∧ off+4 ≤ 2364 := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|ended
  · obtain ⟨B,own⟩ := live_block H live
    obtain ⟨j,x,m,r,d,hx,sh,raw,bad⟩ := (C.active ht hw B own).weak_store ev
    rcases weak_at (extent B H.contract).1 hx bad with ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals
      have eq := (scalar_record sh raw).2.2.1
      exact ⟨_,eq,by unfold number; omega,by unfold number; omega⟩
  obtain ⟨_,_,_,_,_,hx,_,_,bad⟩ := (C.idle ht hw ended).weak_store ev
  exact (bad (standby_free _ (List.mem_of_getElem? hx))).elim

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.Certified.region
