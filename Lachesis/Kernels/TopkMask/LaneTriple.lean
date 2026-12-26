import Kernels.TopkMask.Tickets
import Kernels.TopkMask.LaneLocate

/-! # A least poll has heard from all three leaders

Each of the other leaders has either exited, or stopped at a
rendezvous or poll with at least this many prior rendezvous. Thus
each has issued the increment at this same global phase. -/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
set_option Elab.async false
variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record} {t : S.Thread} {i u : Nat}
    (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)

theorem leader_mark {T : (History.done hc ha hi hx hang hp ok).Trace t}
    (F : T.Finish) (lead : t.2.2.val = 0) (live : i < T.seq.count)
    (valid : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i)
    (completed : X.Ended D t →
      (History.done hc ha hi hx hang hp ok).Present t ∧ T.path.count = T.seq.full.length)
    (status : X.Ended D t ∨ ∃ c, X.WaitsAt D c ∧ X.thOf c = some t)
    (bound : ∀ c, X.WaitsAt D c → X.thOf c = some t →
      3 * Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u ≤ rank runs X c) :
    ∃ a : T.Post i u, ∃ f, a.Marked f := by
  let H := History.done hc ha hi hx hang hp ok
  rcases status with done|⟨b,wait,ht⟩
  · exact History.Trace.mark_completed F (completed done).1 (completed done).2 lead live valid
  obtain ⟨j,k,_,_,_,_,hb,_,_,he⟩ := stage H hx hp wait ht
  have le := bound b wait ht
  rw [rank_of hb] at le
  have clk : Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u ≤ count (runs t) j := by
    split_ifs at le <;> omega
  by_cases posted : Posted runs t j
  · exact T.mark_at_meet he posted lead live valid clk
  obtain ⟨_,_,a,rfl,_,_,_,ga⟩ := locate hc ha hi hx hang hp ok F wait hb posted
  exact a.mark_at_poll ga live valid clk

variable (T : ∀ t, (History.done hc ha hi hx hang hp ok).Trace t) (F : ∀ t, (T t).Finish)

theorem enough (a : (T t).Post i u)
    (C : History.Tickets T F t.1 (t.2.1.val/3))
    (P : (History.done hc ha hi hx hang hp ok).Group t.1
      (History.rawCounter t.1.val (t.2.1.val/3)) (History.counter (t.2.1.val/3))
      C.marks C.phase C.cta (C.last+1))
    (completed : ∀ w, X.Ended D w → (History.done hc ha hi hx hang hp ok).Present w ∧
      (T w).path.count = (T w).seq.full.length)
    (peers : ∀ w : S.Thread, w.1 = t.1 →
      X.Ended D w ∨ ∃ c, X.WaitsAt D c ∧ X.thOf c = some w)
    (bound : ∀ c, ∀ w : S.Thread, w.1 = t.1 → X.WaitsAt D c → X.thOf c = some w →
      3 * Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u ≤ rank runs X c) :
    3 * (a.phase+1) ≤ C.marks.card := by
  let H := History.done hc ha hi hx hang hp ok
  apply P.covered
  intro c lt
  have valid : t.2.1.val/3 < groups S.launches[t.1].ℓ := by have := H.cta t; omega
  obtain ⟨w,hw,hg,eq,lead⟩ := H.group_thread t.1 valid lt (by decide : 0 < 1024)
  have same (f : KLaunch → Nat → Nat) :
      f S.launches[w.1].ℓ (w.2.1.val/3) = f S.launches[t.1].ℓ (t.2.1.val/3) := by
    rw [hg]
    exact congrArg (fun j : Fin S.launches.length => f S.launches[j].ℓ (t.2.1.val/3)) hw
  have live : i < (T w).seq.count := by rw [(T w).same_rows (T t) hw hg]; exact a.live
  have hu : u < Sites.signals S.launches[w.1].ℓ (w.2.1.val/3) i := by
    rw [same (fun l g => Sites.signals l g i)]
    exact a.valid
  have lim (b) (h : X.WaitsAt D b) (ht : X.thOf b = some w) :
      3 * Sites.slot S.launches[w.1].ℓ (w.2.1.val/3) i u ≤ rank runs X b := by
    rw [same (fun l g => Sites.slot l g i u)]
    exact bound b w hw h ht
  obtain ⟨p,e,he⟩ := leader_mark hc ha hi hx hang hp ok (F w) lead live hu
    (completed w) (peers w hw) lim
  obtain ⟨mem,pos,here⟩ := C.tag hw hg (.row p he)
  refine ⟨e,mem,?_,here.trans eq⟩
  rw [pos,History.Trace.Post.phase,History.Trace.Post.phase,same (fun l g => Sites.phase l g i)]

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.enough
