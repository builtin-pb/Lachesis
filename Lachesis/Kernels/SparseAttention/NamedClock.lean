import Kernels.SparseAttention.NamedCover
import Kernels.SparseAttention.SoftStore

/-! # Counting a lane's two barrier words by its meeting number

Every mark consumes one meeting. Records with no meeting therefore
preserve the pair of turn counts. This lets sites in the trace
advance the counters even when the trace omits intervening silent
instructions. -/

namespace Lachesis.SparseAttention.Named
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j m x y n pc : Nat} {r : Rec} {b : Bar} {u : Told}

structure Bell (H : History k d) (t : Thread k) (m i : Nat) (r : Rec) : Prop where
  atRun : (H.runs t)[i]? = some r
  meet : ∃ o ins, MeetR r (.meet t.1 (wp t) full m) o ins

theorem Bell.time (a : Bell H t m i r) : (H.st t i).meets = m := by
  obtain ⟨_,_,h⟩ := a.meet
  exact (Loc.meet.inj (H.count a.atRun h).choose_spec).2.2.2.symm

theorem Bell.next (a : Bell H t m i r) : (H.st t (i+1)).meets = m+1 := by
  obtain ⟨_,_,h⟩ := a.meet
  rw [H.counts a.atRun ⟨_,_,_,h⟩,a.time]

theorem barBell (hr : (H.runs t)[i]? = some (record t m pc b u)) :
    Bell H t m i (record t m pc b u) := ⟨hr,⟨pc,b.id.val⟩,u.ins,0,0,rfl⟩

theorem no_turn {rs : List Rec} {c : Nat} (hr : rs[i]? = some r)
    (off : ∀ u v, ¬Mark c b r u v) : turn rs c b (i+1) = turn rs c b i := by
  have miss := Bool.eq_false_iff.mpr (show marked c b r ≠ true by
    intro hit
    obtain ⟨u,v,h⟩ := marked_iff.mp hit
    exact off u v h)
  rw [turn,turn,List.take_add_one,hr,List.countP_append]
  simp [miss]

theorem steady (le : i ≤ j) (len : j ≤ (H.runs t).length) (past : H.Past t j)
    (same : (H.st t i).meets = (H.st t j).meets) :
    turn (H.runs t) t.1 b j = turn (H.runs t) t.1 b i := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    have eq := H.monotone le (by omega : j ≤ (H.runs t).length)
    have eq' := H.monotone (Nat.le_succ j) len
    have hp := past.mono (Nat.le_succ j)
    rw [← ih (by omega) hp (le_antisymm eq (eq'.trans same.ge))]
    refine no_turn (List.getElem?_eq_getElem len) ?_
    intro u v h
    rcases classify hp (List.getElem?_eq_getElem len) with bare|⟨b,m,p,w,_,e⟩
    · exact bare.own _ (List.mem_of_getElem? h.1) _ (List.mem_singleton_self _)
        _ _ (List.mem_singleton_self _)
    · have bell := barBell (H := H) (t := t) ((List.getElem?_eq_getElem len).trans (congrArg some e))
      have adj : (H.st t j).meets = (H.st t (j+1)).meets :=
        le_antisymm eq' (same.ge.trans eq)
      exact Nat.ne_of_lt (Nat.lt_succ_self m) ((bell.time.symm.trans adj).trans bell.next)

/-- At every performed position of this meeting count, these are the
turns on the pair's word and on the four-warp word respectively. -/
def Clock (H : History k d) (t : Thread k) (m x y : Nat) : Prop :=
  ∀ i, i ≤ (H.runs t).length → H.Past t i → (H.st t i).meets = m →
    turn (H.runs t) t.1 (Soft.sync (wp t)) i = x ∧ turn (H.runs t) t.1 .all i = y

theorem Bell.index (h : Bell H t m i r) (clock : Clock H t m x y) (past : H.Past t i) :
    turn (H.runs t) t.1 (Soft.sync (wp t)) i = x ∧ turn (H.runs t) t.1 .all i = y :=
  clock i (List.getElem?_eq_some_iff.mp h.atRun).1.le past h.time

theorem Bell.step {x' y' : Nat} (h : Bell H t m i r) (clock : Clock H t m x y)
    (pair : turn (H.runs t) t.1 (Soft.sync (wp t)) i = x →
      turn (H.runs t) t.1 (Soft.sync (wp t)) (i+1) = x')
    (all : turn (H.runs t) t.1 .all i = y → turn (H.runs t) t.1 .all (i+1) = y') :
    Clock H t (m+1) x' y' := by
  intro j len past time
  have lt : i < j := by
    by_contra! le
    have := H.monotone le (List.getElem?_eq_some_iff.mp h.atRun).1.le
    have := h.time
    omega
  have atBell := h.index clock (past.mono lt.le)
  have eq := h.next.trans time.symm
  rw [steady lt len past eq,steady (b := .all) lt len past eq]
  exact ⟨pair atBell.1,all atBell.2⟩

theorem Bell.same (h : Bell H t m i r) (clock : Clock H t m x y)
    (off : ∀ b u v, ¬Mark t.1 b r u v) : Clock H t (m+1) x y :=
  h.step clock (fun e => (no_turn h.atRun (off _)).trans e)
    (fun e => (no_turn h.atRun (off _)).trans e)

theorem other {b' : Bar} (different : b ≠ b') :
    ∀ v w, ¬Mark t.1 b' (record t m pc b u) v w := by
  intro v w h
  have eq : arrival t.1 b (u.own 2) = arrival t.1 b' v :=
    List.cons.inj (Option.some.inj h.1) |>.1
  have ids := congrArg Ev.fp eq
  simp only [arrival,Ev.fp,List.cons.injEq,Loc.bar.injEq] at ids
  exact different (id_inj ids.1.2)

private theorem separate (w : Nat) : Soft.sync w ≠ .all := by
  unfold Soft.sync
  split <;> decide

theorem Clock.pair (h : Clock H t m x y)
    (a : (H.runs t)[i]? = some (record t m pc (Soft.sync (wp t)) u)) :
    Clock H t (m+1) (x+1) y := by
  refine (barBell a).step h (fun e => ?_) (fun e => (no_turn a (other (separate _))).trans e)
  rw [turn_succ a (c := t.1) (b := Soft.sync (wp t))
      (u := u.own 2) (v := u.own 3) ⟨rfl,rfl⟩,e]

theorem Clock.all (h : Clock H t m x y)
    (a : (H.runs t)[i]? = some (record t m pc .all u)) :
    Clock H t (m+1) x (y+1) := by
  refine (barBell a).step h (fun e => (no_turn a (other (separate _).symm)).trans e) (fun e => ?_)
  rw [turn_succ a (c := t.1) (b := .all) (u := u.own 2) (v := u.own 3) ⟨rfl,rfl⟩,e]

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.Clock.all
