import Kernels.MoeDispatch.Meet.Aligned

/-! # Index the meetings by their ordinal

Between two known offers the meeting counter never decreases. In a
walk ending with counter n, exhibiting one instruction per ordinal
below n therefore accounts for every offer, including any on a cut.
No classification of the intervening memory instructions is needed. -/

namespace Lachesis.Dispatch.Meet
open Front Warp
open AllReduce.Meet (mono advance)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {sites : Sites}
    {i j k m n pc : Nat} {rs : Actions} {b : Flow.Regs}

structure Slot (sites : Sites) (P : H.Prefix t allow) (m i : Nat) : Prop where
  regular : Regular (S := S) sites t (P.recd i)
  offered : ∃ o a, MeetR (P.recd i) ((S.prog.env t).meet Lachesis.full m) o a

def Found (sites : Sites) (P : H.Prefix t allow) (n m : Nat) : Prop :=
  ∃ i < n, Slot sites P m i

theorem bound (live : ∀ x, i ≤ x → x < j → ¬Exited (S.prog.env t) (P.state x))
    (le : i ≤ j) : (P.state i).meets ≤ (P.state j).meets := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j lo ih =>
    exact (ih fun x hx h => live x hx (by omega)).trans
      (mono (P.toTrack.next j (live j lo (by omega))))

variable {l : Location} {o : Offer} {a : Offers}

theorem increment (live : ¬Exited (S.prog.env t) (P.state i))
    (off : MeetR (P.recd i) l o a) :
    (P.state (i+1)).meets = (P.state i).meets + 1 :=
  (advance (P.toTrack.next i live) off).choose_spec.2

theorem Slot.number (s : Slot sites P m i) (live : ¬Exited (S.prog.env t) (P.state i)) :
    (P.state i).meets = m := by
  obtain ⟨_,_,off⟩ := s.offered
  obtain ⟨_,eq,-⟩ := advance (P.toTrack.next i live) off
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  omega

theorem unique (live : ∀ x < n, ¬Exited (S.prog.env t) (P.state x))
    (off : MeetR (P.recd i) l o a) (hi : i < n)
    (found : Found sites P n (P.state i).meets) : Regular (S := S) sites t (P.recd i) := by
  obtain ⟨k,hk,s⟩ := found
  have eq := s.number (live k hk)
  rcases lt_trichotomy i k with lt|rfl|gt
  · have lo := bound (P := P) (fun x _ h => live x (h.trans hk)) (show i+1 ≤ k from lt)
    have := increment (live _ hi) off
    omega
  · exact s.regular
  · obtain ⟨_,_,v⟩ := s.offered
    have lo := bound (P := P) (fun x _ h => live x (h.trans hi)) (show k+1 ≤ i from gt)
    have := increment (live _ hk) v
    omega

theorem below (w : P.toTrack.Walk 0 n pc m b rs) (hi : i < n)
    (off : MeetR (P.recd i) l o a) : (P.state i).meets < m := by
  have live x hx := (w.path.at_step (Nat.zero_le x) hx).1
  have lo := bound (P := P) (fun x _ h => live x h) (show i+1 ≤ n from hi)
  rw [w.here.mt,increment (live i hi) off] at lo
  exact lo

theorem complete (w : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (all : ∀ j < m, Found sites P n j) : Scheduled sites (fun _ => True) P := by
  intro i live hi _ l o a off
  have lt : i < n := by
    rcases (hi.trans (P.upper w)).lt_or_eq with h|rfl
    · exact h
    exact (live (by rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)])).elim
  exact unique (P := P) (fun x h => (w.path.at_step (Nat.zero_le x) h).1)
    off lt (all _ (below w lt off)) l o a off

theorem barrier_slot {y : Told} (eq : P.recd i = barrier (S := S) t m pc y)
    (pos : sites t.1.val (t.2.2.val/32) m = pc) : Slot sites P m i := by
  constructor <;> rw [eq]
  · intro l o a off
    obtain ⟨s,hs,hx⟩ := off.mem
    simp [barrier,rendezvous,barEvs] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    exact ⟨(by intro h; cases h),m,rfl,pos.symm,fun _ => rfl⟩
  · exact ⟨_,_,0,0,rfl⟩

theorem ballot_slot {x : Nat} {y : Told} (eq : P.recd i = ballot (S := S) t m pc x y)
    (pos : sites t.1.val (t.2.2.val/32) m = pc)
    (free : ¬IsBar (S := S) t pc) : Slot sites P m i := by
  constructor <;> rw [eq]
  · intro l o a off
    obtain ⟨s,hs,hx⟩ := off.mem
    simp [ballot,rendezvous] at hs
    rcases hs with rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    refine ⟨(by intro h; cases h),m,rfl,?_⟩
    rw [pos]
    exact ⟨rfl,fun hb => (free hb).elim⟩
  · exact ⟨_,_,0,0,rfl⟩

end Lachesis.Dispatch.Meet
#print axioms Lachesis.Dispatch.Meet.complete
