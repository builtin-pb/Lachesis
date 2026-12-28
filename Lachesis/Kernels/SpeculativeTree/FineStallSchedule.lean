import Kernels.SpeculativeTree.FineStallClock
import Kernels.SpeculativeTree.ChunkCompare

/-! # The scheduled positions in the two parallel grids -/

namespace Lachesis.SpeculativeTree.Stall
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}
  {i j m k N last cut : Nat} {r : Record} {f : Nat → Bool}
  {allow : Record → Prop} {T : Track (S.prog.env t) allow}

def EventAt (t : S.Thread) (m : Nat) (bar : Bool) (r : Record) : Prop :=
  if bar then ∃ pc y, r = Dispatch.barrier (S:=S) t m pc y
  else ∃ pc x y, r = Dispatch.ballot (S:=S) t m pc x y

theorem EventAt.offer {bar : Bool} (h : EventAt (S:=S) t m bar r) :
    ∃ o a, MeetR r ((S.prog.env t).meet full m) o a := by
  unfold EventAt at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h
    exact ⟨_,_,0,0,rfl⟩
  obtain ⟨_,_,_,rfl⟩ := h
  exact ⟨_,_,0,0,rfl⟩

theorem EventAt.barrier {bar : Bool} (h : EventAt (S:=S) t m bar r)
    (eq : (H.runs t)[i]? = some r) : H.barAt t i ↔ bar := by
  cases bar <;> simp only [EventAt,Bool.false_eq_true,↓reduceIte] at h
  · obtain ⟨_,_,_,rfl⟩ := h
    constructor
    · rintro ⟨_,_,_,record⟩
      have len := congrArg (fun r : Record => r.own.length) (Option.some.inj (eq.symm.trans record))
      exact (show (2:Nat) ≠ 4 by decide).elim len
    · intro z; contradiction
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨fun _ => rfl,fun _ => ⟨_,_,_,eq⟩⟩

theorem EventAt.arrive {bar : Bool} {σ : Stall S n calls}
    (h : EventAt (S:=S) t m bar r) (eq : (σ.H.runs t)[i]? = some r) (p : σ.H.Posted t i 0) :
    σ.Offered t m := by
  unfold EventAt at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h
    exact p.barrier eq
  obtain ⟨_,_,_,rfl⟩ := h
  exact p.ballot eq

structure Schedule (H : History S programs n calls) (t : S.Thread)
    {allow : Record → Prop} (T : Track (S.prog.env t) allow)
    (N last cut : Nat) (f : Nat → Bool) : Prop where
  start : (T.state 0).meets = 0
  route : ∃ rs, T.Walk 0 last (S.prog.env t).code.length N [] rs
  slots : ∀ m < N, ∃ i < last, EventAt (S:=S) t m (f m) (T.recd i)
  le : cut ≤ last
  agree : ∀ i < cut, (H.runs t)[i]? = some (T.recd i)
  finish : ∀ e i, H.X.ev e = .own t (t,i) 0 .exit → i < cut
  align : ∀ e i l o a, H.X.ev e = .own t (t,i) 0 (.meet l o a) →
    i ≤ cut ∧ i < last ∧ (∃ a', MeetR (T.recd i) l o a') ∧ (H.barAt t i → i < cut)

namespace Schedule
variable (q : Schedule H t T N last cut f)
include q

theorem inc (le : i ≤ j) (hj : j ≤ last) :
    (T.state i).meets ≤ (T.state j).meets := by
  obtain ⟨_,w⟩ := q.route
  exact Meet.bound (T:=T) (fun _ _ h => (w.path.at_step (Nat.zero_le _) (h.trans_le hj)).1) le

theorem past (hi : i ≤ last) (hm : m < (T.state i).meets) :
    ∃ j < i, EventAt (S:=S) t m (f m) (T.recd j) := by
  obtain ⟨_,w⟩ := q.route
  have h := hm.trans_le (q.inc hi le_rfl)
  rw [w.here.mt] at h
  obtain ⟨j,hj,s⟩ := q.slots m h
  obtain ⟨_,_,v⟩ := s.offer
  refine ⟨j,?_,s⟩
  by_contra! ge
  exact hm.not_ge ((q.inc ge hj.le).trans_eq (Meet.ordinal w hj v))

theorem now {l o a} (hi : i < last) (h : MeetR (T.recd i) l o a) :
    let m := (T.state i).meets
    m < N ∧ EventAt (S:=S) t m (f m) (T.recd i) := by
  obtain ⟨_,w⟩ := q.route
  have eq := Meet.increment (T:=T) (w.path.at_step (Nat.zero_le _) hi).1 h
  have lt : (T.state i).meets < (T.state (i+1)).meets := eq.symm ▸ Nat.lt_succ_self _
  have hn := lt.trans_le (q.inc hi le_rfl)
  rw [w.here.mt] at hn
  obtain ⟨j,hj,s⟩ := q.past hi lt
  obtain ⟨_,_,v⟩ := s.offer
  have ji : j = i := by
    by_contra ne
    have l := (q.inc (show j+1 ≤ i by omega) hi.le)
    rw [Meet.increment (w.path.at_step (Nat.zero_le _) (hj.trans_le hi)).1 v,
      Meet.ordinal w (hj.trans_le hi) v] at l
    omega
  exact ⟨hn,ji ▸ s⟩

end Schedule
end Lachesis.SpeculativeTree.Stall
