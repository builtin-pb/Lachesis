import Kernels.SpeculativeTree.ChunkAccept
import Kernels.SpeculativeTree.Launch
import Kernels.MoeDispatch.Meet.Early

/-! # Full-mask schedules including failed shuffles

Follow Dispatch's numbering argument with one strengthening. A predicted
offer cannot come from any failing step, including a missing-source
shuffle with matching offers. -/
namespace Lachesis.SpeculativeTree.Meet
open Front Warp
open Dispatch (ballot rendezvous barrier)

export Dispatch.Meet (Sites)
abbrev Actions := List (Nat × Record)

variable {S : Launches} {count : Nat} {calls : Nat → Batch} {H : History S programs count calls} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {l : Location} {o : Offer} {ins : Offers}
    {sites : Sites} {cap : Nat → Prop}

def Regular (sites : Sites) (t : S.Thread) (r : Record) : Prop :=
  ∀ l o ins, MeetR r l o ins → r.fails = false ∧
    ∃ m, l = (S.prog.env t).meet full m ∧
      Compatible (S := S) t (sites t.1.val (t.2.2.val/32) m) o

def Scheduled (sites : Sites) (cap : Nat → Prop) (P : H.Prefix t allow) : Prop :=
  ∀ i, ¬Exited (S.prog.env t) (P.state i) → i ≤ P.cut → cap (P.state i).meets →
    Regular (S := S) sites t (P.recd i)

theorem quiet {r : Record}
    (hr : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st) :
    Regular (S := S) sites t r := by
  intro l o ins hm
  obtain ⟨st,hs,h⟩ := hm.mem
  exact (hr st hs _ _ _ h).elim

theorem upper {n m : Nat} {rs : Actions}
    (walk : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs) : P.cut ≤ n := by
  by_contra! lt
  apply P.running n lt
  rw [Exited,walk.here.pc,List.getElem?_eq_none (by omega)]

theorem scheduled {n m : Nat} {rs : Actions}
    (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (all : ∀ i r, (i,r) ∈ rs → Regular (S := S) sites t r) :
    Scheduled sites cap P := by
  intro i live hi _
  have lt : i < n := by
    rcases (hi.trans (upper path)).lt_or_eq with h|rfl
    · exact h
    exact (live (by rw [Exited,path.here.pc,List.getElem?_eq_none (by omega)])).elim
  rcases (path.path.at_step (Nat.zero_le _) lt).2 with eq|mem
  · rw [eq]; exact quiet (by simp)
  · exact all i _ mem

variable {i j k m n pc : Nat} {rs : Actions} {b : Flow.Regs}
open AllReduce.Meet (mono advance)

structure Slot (sites : Sites) (P : H.Prefix t allow) (m i : Nat) : Prop where
  regular : Regular (S := S) sites t (P.recd i)
  offered : ∃ o a, MeetR (P.recd i) ((S.prog.env t).meet Lachesis.full m) o a

def Found (sites : Sites) (P : H.Prefix t allow) (n m : Nat) : Prop :=
  ∃ i < n, Slot sites P m i

section
variable {T : Track (S.prog.env t) allow}

theorem bound (live : ∀ x, i ≤ x → x < j → ¬Exited (S.prog.env t) (T.state x))
    (le : i ≤ j) : (T.state i).meets ≤ (T.state j).meets := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j lo ih =>
    exact (ih fun x hx h => live x hx (by omega)).trans
      (mono (T.next j (live j lo (by omega))))

variable {l : Location} {o : Offer} {a : Offers}

theorem increment (live : ¬Exited (S.prog.env t) (T.state i))
    (off : MeetR (T.recd i) l o a) :
    (T.state (i+1)).meets = (T.state i).meets + 1 :=
  (advance (T.next i live) off).choose_spec.2

end

variable {a : Offers}

theorem Slot.number (s : Slot sites P m i) (live : ¬Exited (S.prog.env t) (P.state i)) :
    (P.state i).meets = m := by
  obtain ⟨_,_,off⟩ := s.offered
  obtain ⟨_,eq,-⟩ := advance (P.next i live) off
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  omega

theorem unique (live : ∀ x < n, ¬Exited (S.prog.env t) (P.state x))
    (off : MeetR (P.recd i) l o a) (hi : i < n)
    (found : Found sites P n (P.state i).meets) : Regular (S := S) sites t (P.recd i) := by
  obtain ⟨k,hk,s⟩ := found
  have eq := s.number (live k hk)
  rcases lt_trichotomy i k with lt|rfl|gt
  · have lo := bound (T := P.toTrack) (fun x _ h => live x (h.trans hk)) (show i+1 ≤ k from lt)
    have := increment (live _ hi) off
    omega
  · exact s.regular
  · obtain ⟨_,_,v⟩ := s.offered
    have lo := bound (T := P.toTrack) (fun x _ h => live x (h.trans hi)) (show k+1 ≤ i from gt)
    have := increment (live _ hk) v
    omega

theorem below (w : P.toTrack.Walk 0 n pc m b rs) (hi : i < n)
    (off : MeetR (P.recd i) l o a) : (P.state i).meets < m := by
  have live x hx := (w.path.at_step (Nat.zero_le x) hx).1
  have lo := bound (T := P.toTrack) (fun x _ h => live x h) (show i+1 ≤ n from hi)
  rw [w.here.mt,increment (live i hi) off] at lo
  exact lo

theorem complete (w : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (all : ∀ j < m, Found sites P n j) : Scheduled sites (fun _ => True) P := by
  intro i live hi _ l o a off
  have lt : i < n := by
    rcases (hi.trans (upper w)).lt_or_eq with h|rfl
    · exact h
    exact (live (by rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)])).elim
  exact unique (P := P) (fun x h => (w.path.at_step (Nat.zero_le x) h).1)
    off lt (all _ (below w lt off)) l o a off

theorem barrier_slot {y : Told} (eq : P.recd i = Dispatch.barrier (S := S) t m pc y)
    (pos : sites t.1.val (t.2.2.val/32) m = pc) : Slot sites P m i := by
  constructor <;> rw [eq]
  · intro l o a off
    obtain ⟨s,hs,hx⟩ := off.mem
    simp [Dispatch.barrier,rendezvous,barEvs] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    exact ⟨rfl,m,rfl,pos.symm,fun _ => rfl⟩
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
    refine ⟨rfl,m,rfl,?_⟩
    rw [pos]
    exact ⟨rfl,fun hb => (free hb).elim⟩
  · exact ⟨_,_,0,0,rfl⟩


end Lachesis.SpeculativeTree.Meet
