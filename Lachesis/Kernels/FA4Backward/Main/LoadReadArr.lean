import Kernels.FA4Backward.Main.LoadReadReturn
import Kernels.FA4Backward.Main.LoadReadVote

/-! # Seats of the loader and the two kinds of consumers

One event is labelled by the caller's embedding of one send in
its thread. Injectivity in the other direction uses disjoint
intervals, the rank and the intra-interval ordinal. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {w : Word} {t : S.Thread} {a e : H.E} {i j k r c : Nat} {z : Feed} {b : Bool}

theorem Feed.Ticket.bounds (h : z.Ticket b D t c i k) :
    z.slot b D t i < z.send b D t i k ∧
    z.send b D t i k < ((z.book b D t).turn (z.sectionNo (work D t) i)).length := by
  cases b
  · exact h.use_bound
  exact h.load_bound

theorem Feed.Ticket.ordinal (h : z.Ticket b D t c i k) (g : z.Ticket b D t c j r)
    (lt : i < j) : z.sendAt b D t i k < z.sendAt b D t j r :=
  lt_of_lt_of_le (Book.apart _ (z.advancing lt g.turn) h.bounds.2) (Nat.le_add_right _ _)

theorem Feed.Ticket.identity (h : z.Ticket b D t c i k) (g : z.Ticket b D t c j r)
    (loc : z.postAt b D t c i k = z.postAt b D t c j r) : i = j ∧ k = r := by
  have direct (p : z.sendAt b D t i k = z.sendAt b D t j r) : i = j ∧ k = r := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((h.ordinal g lt).ne p).elim
    · exact ⟨rfl,h.seat_eq g (Nat.add_left_cancel p)⟩
    exact ((g.ordinal h gt).ne p.symm).elim
  cases b
  · exact direct loc
  have origin := h.blockEq.symm.trans g.blockEq
  cases x : z.extra c k <;> cases y : z.extra c r <;>
    simp only [Feed.fromBlock,Feed.postAt,x,y,Bool.false_eq_true,Bool.true_and,↓reduceIte] at origin loc
  · exact direct loc
  · omega
  · omega
  obtain ⟨_,odd,tile,hk⟩ := h.odd x
  have hr := (g.odd y).2.2.2
  refine ⟨?_,hk.trans hr.symm⟩
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((Feed.vote_ord odd h.chosen tile lt g.turn fun e => (h.kt e).2).ne loc).elim
  · exact eq
  exact ((Feed.vote_ord odd g.chosen tile gt h.turn fun e => (g.kt e).2).ne loc.symm).elim

def Arr (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (w : Word) (i k : Nat) (a : H.E) : Prop :=
  ∃ (t : S.Thread) (z : Feed) (b : Bool) (c : Nat),
    z.Ticket b D t c i k ∧ w = .mb c (z.offset b) ∧
    (z.stamp b c k).here H a t (pos t (z.postAt b D t c i k)) ∧
    Effect H a t (pos t (z.postAt b D t c i k)) w ((Word.mode w i).upd k)

namespace Arr

theorem words (h : Arr D H pos w i k a) :
    ∃ c p, w = .mb c p ∧ p ∈ [0,8,16,24,32,40,48,56,304,312,320] := by
  obtain ⟨_,z,b,_,ticket,ew,_⟩ := h
  exact ⟨_,_,ew,z.full_or_empty b fun kt => (ticket.kt kt).1⟩

theorem bytes (h : Arr D H pos w i k a) : H.X.fp a = w.bytes := by
  obtain ⟨_,_,_,_,_,_,_,sent⟩ := h
  exact sent.bytes

theorem update (h : Arr D H pos w i k a) :
    Ring.Arrival H.X a ((Word.mode w i).upd k) := by
  obtain ⟨_,_,_,_,_,_,_,sent⟩ := h
  exact sent.update

theorem bounds (h : Arr D H pos w i k a) : k < (Word.mode w i).slots := by
  obtain ⟨_,z,b,c,ticket,rfl,_⟩ := h
  rw [z.slots b c i fun kt => (ticket.kt kt).1]
  exact ticket.limit

theorem unique (h : Arr D H pos w i k a) (g : Arr D H pos w i k e) : a = e := by
  obtain ⟨t,z,b,c,ht,rfl,n,_⟩ := h
  obtain ⟨u,y,d,l,hu,eq,m,_⟩ := g
  obtain ⟨rfl,peq⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Feed.index_eq peq
  obtain rfl := ht.unique hu
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  exact inj ((n name named).trans (m name named).symm)

theorem seat (h : Arr D H pos w i k a) (g : Arr D H pos w j r a)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t)) :
    i = j ∧ k = r := by
  obtain ⟨t,z,b,c,ht,rfl,n,_⟩ := h
  obtain ⟨u,y,d,l,hu,eq,m,_⟩ := g
  obtain ⟨rfl,peq⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Feed.index_eq peq
  obtain ⟨name,_,_,named,_⟩ := H.graph
  obtain ⟨rfl,same⟩ := Stamp.thread ((n name named).symm.trans (m name named))
  have loc := (emb ht.active).mono.injective same
  exact ht.identity hu loc

end Arr
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Arr.unique
#print axioms Lachesis.Backward.Main.Load.Arr.seat
