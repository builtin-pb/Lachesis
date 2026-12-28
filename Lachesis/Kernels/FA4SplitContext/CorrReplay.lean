import Kernels.FA4SplitContext.CorrEffect
import Kernels.FA4SplitContext.CorrPositions
import Kernels.FA4SplitContext.CorrSource
import Kernels.FA4SplitContext.W15Word

/-! # Completed correction scripts and global destinations
An action is identified by its instruction index in the ordered
suffix. This index remains unique even when the producer loops. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Loc} {t : S.Thread} {B : Block c}
  {A : Nat → Nat → Factors} {F : Nat → Final} {z : Nat → Packed}
  {q k i v : Nat} {fp : List Location} {es : List (Entry Location)}

structure Replayed (H : History c S p f a) : Prop where
  idle : ∀ {t : S.Thread}, t.1.val = 1 → t.2.2.val/128 = 2 →
    c.tickets c.batch ≤ t.2.1.val → Nonempty (Along 0 (standby c p f t) (H.runs t))
  active : ∀ {t : S.Thread}, t.1.val = 1 → t.2.2.val/128 = 2 →
    ∀ B : Block c, c.owner B.b (256*B.m) B.h B.s = t.2.1.val →
    ∃ A F z, Nonempty (Along 0 (B.trace p f t A F z) (H.runs t))

theorem located (P : Along 0 es (H.runs t))
    (at_ : ownAt H.runs t q k i = some (.acc ⟨fp,.write .weak v⟩)) :
    ∃ j x m r, es[j]? = some x ∧ P.pos j = q ∧ x.shape m r ∧
      (r.own[k]?).bind (·[i]?) = some (.acc ⟨fp,.write .weak v⟩) ∧ ¬ StoreFree x := by
  obtain ⟨r,hr,raw⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨j,x,hx,rfl⟩ := P.cover hr (by rintro rfl; simp at raw)
  obtain ⟨_,hr',shape,_⟩ := P.visit hx
  cases hr'.symm.trans hr
  refine ⟨j,x,_,r,hx,rfl,shape,raw,?_⟩
  obtain ⟨row,hs,hi⟩ := Option.bind_eq_some_iff.mp raw
  intro free
  exact free shape _ _ (List.mem_flatten.mpr
    ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hi⟩)

theorem Replayed.busy (R : Replayed H) (ht : t.1.val = 1) (warp : t.2.2.val/128 = 2)
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s = t.2.1.val := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with yes|no
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket yes
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    exact ⟨⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩,own⟩
  obtain ⟨P⟩ := R.idle ht warp no
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨_,_,_,_,hx,_,_,_,bad⟩ := located P at_
  exact (bad (standby_free warp (List.mem_of_getElem? hx)).free).elim

theorem place (warp : t.2.2.val/128 = 2)
    (P : Along 0 (B.trace p f t A F z) (H.runs t))
    {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩))
    (hit : H.X.In w (none,l)) :
    ∃ b off n j i x, (B.ending p f t F z)[j]? = some x ∧
      B.Target t.2.2.val b off n x.pc i ∧
      name w = .own t (P.pos ((B.earlyActions p f t A).length+j)) 0 i ∧
      l ∈ arrayBytes c p.ℓ b off n := by
  obtain ⟨_,i,eq,named,at_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨d,x,_,_,hx,pos,shape,idx,wr⟩ := located P at_
  obtain ⟨s,j,rfl,mem⟩ := Block.store_position warp hx wr
  obtain ⟨rfl,pad|⟨b,off,n,target,rfl⟩⟩ := s.effect shape idx
  · obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := pad
    rw [In,W15.shared_fp ev] at hit
    obtain ⟨_,_,impossible⟩ := W15.shared_byte hit
    contradiction
  refine ⟨b,off,n,j,i,x,mem,target,?_,?_⟩
  · rw [pos]
    exact named
  rw [In,fp_own ev,Ev.fp,H.heap_names (i:=1) (by simp [H.launches])
    (fun _ => bytesAt.heap (H.bytes b (target.room H.contract)))] at hit
  simpa using hit

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.place
