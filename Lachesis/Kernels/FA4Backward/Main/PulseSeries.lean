import Kernels.FA4Backward.Main.PulseArr

/-! # Lifting checks within a repeated interval to the protocol

The poll of positive phase j is always in a strictly later interval
than the poll of positive phase j−1. The two tests of +72 during
warmup do not break the rule since one tests the initial phase. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

variable {b : Book} {turn slot : Nat → Nat}

theorem series (booked : b.Exact (Main.actions D t))
    (valid : ∀ j, j ≤ m → (j = m ∨ 0 < j) →
      turn j < b.count ∧ (b.turn (turn j))[slot j]? = some (poll t p j))
    (step : ∀ i j, 0 < i → i < j → j ≤ m → turn i < turn j) :
    Series D t p (fun j => b.baseAt (turn j)+slot j) m := by
  have sent (j : Nat) (hj : j ≤ m) (lo : j = m ∨ 0 < j) :=
    booked.get (valid j hj lo).1 (valid j hj lo).2
  have lt (i j : Nat) (hi : 0 < i) (ij : i < j) (hj : j ≤ m) :=
    lt_of_lt_of_le (Book.apart b (step i j hi ij hj)
      (List.getElem?_eq_some_iff.mp (valid i (by omega) (.inr hi)).2).1)
      (Nat.le_add_right _ (slot j))
  exact ⟨sent m le_rfl (.inl rfl),
    fun j hj h => ⟨sent j h.le (.inr hj),lt j m hj h le_rfl⟩,
    fun i j hi ij hj => lt i j hi ij hj.le⟩

def Checked (D : Setup S) (t : S.Thread) (n p m : Nat) :=
  ∃ f, p ∈ offsets ∧ Series D t p f m ∧ f m < n

theorem Checked.heard (h : Checked D t n p m) (active : Active D t)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t
       (Main.actions D t) (pos t))
    {o : H.E} {x} (ev : H.X.ev o = .own t (t,pos t n) k x)
    {mode : Ring.Mode} {seat : Nat}
    (update : Ring.Arrival H.X a (mode.upd seat))
    (root : a = o ∨ (H.X.issueOf a = some o ∧ ∃ y, x = .issue y)) :
    Heard D H pos a (block t) p m := by
  obtain ⟨f,hp,s,lt⟩ := h
  obtain ⟨q,hq,before⟩ := s.prior active hp emb ev (emb.mono lt)
  refine ⟨q,hq,?_⟩
  have hr := hq.blocking.facts H.ok
  rcases root with rfl | ⟨issue,y,rfl⟩
  · have step := update.modifies (Ring.Mode.upd_obj ..)
    exact .single (.inl (.inl ⟨.inl hr.blocks,before,.inr
      ⟨.inl step.writes,.inr (.inl fun w => w.2 step.reads)⟩⟩))
  have first : H.X.Before q o :=
    .single (.inl (.inl ⟨.inl hr.blocks,before,.inr
      ⟨.inr (.inr (.inl ⟨a,issue⟩)),.inr (.inl (by simp [WriteOnly,Writes,acc?,ev]))⟩⟩))
  exact first.tail (.inl (.inr (.inl issue)))

structure Ticket (D : Setup S) (t : S.Thread) (p c i k : Nat) : Prop extends Site D t p c i k where
  prior : Needs p i k (Checked D t (sendAt D t p i k))

theorem Ticket.arrive (s : Ticket D t p c i k)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t
      (Main.actions D t) (pos t))
    {o : H.E} {x} {d} (ev : H.X.ev o = .own t (t,pos t (sendAt D t p i k)) d x)
    (root : a = o ∨ (H.X.issueOf a = some o ∧ ∃ y, x = .issue y))
    (name : (stamp p c k).here H a t (pos t (sendAt D t p i k)))
    (fp : H.X.fp a = sharedBytes c p 8)
    (update : Ring.Arrival H.X a ((Word.internal p).upd k)) :
    Arr D H pos (.mb c p) i k a := by
  refine ⟨t,p,c,s.toSite,rfl,name,fp,?_,s.prior.map fun _ _ h =>
    h.heard s.active emb ev update root⟩
  rwa [Word.mode_internal s.port]

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Ticket.arrive
