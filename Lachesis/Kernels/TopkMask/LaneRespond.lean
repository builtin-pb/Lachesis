import Kernels.TopkMask.TicketGroup
import Kernels.TopkMask.LaneTriple
import Kernels.TopkMask.LaneSpin
import Kernels.TopkMask.LaneProgress
import Kernels.TopkMask.FlagOrder

/-! # A first stalled launch has an answer

For a poll the three marks imply a sufficient count. Its own leader
has not issued the exit mark yet, so the counter has not been reset.
Collective waits use the same ranking, ordered after that poll. -/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
set_option Elab.async false
variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record} {t : S.Thread} {b : E}
    (hc : Contract S [text.program]) (ha : S.Admits [text.program])

theorem poll_answer (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)
    (clean : ¬G.Failed)
    (T : ∀ t, (History.done hc ha hi hx hang hp ok).Trace t)
    (F : ∀ t, (T t).Finish)
    (completed : ∀ w, X.Ended D w → (History.done hc ha hi hx hang hp ok).Present w ∧
      (T w).path.count = (T w).seq.full.length)
    (prior : ∀ j < t.1.val, Ready G j)
    (later : ∀ w : S.Thread, t.1.val < w.1.val → ∀ e, X.thOf e = some w → ¬D e)
    (peers : ∀ w : S.Thread, w.1 = t.1 →
      X.Ended D w ∨ ∃ c, X.WaitsAt D c ∧ X.thOf c = some w)
    (wait : X.WaitsAt D b)
    (least : ∀ c, ∀ w : S.Thread, w.1 = t.1 → X.WaitsAt D c → X.thOf c = some w →
      rank runs X b ≤ rank runs X c)
    {j k x} (hb : X.ev b = .own t (t,j) k x) (np : ¬Posted runs t j) :
    ¬X.Blocked D G b := by
  let H := History.done hc ha hi hx hang hp ok
  obtain ⟨i,u,a,rfl,he,z,y,hz⟩ := locate hc ha hi hx hang hp ok (F t) wait hb np
  have valid : t.2.1.val/3 < groups S.launches[t.1].ℓ := by have := H.cta t; omega
  obtain ⟨C⟩ := History.Tickets.exists_of T F (κ := t.1) valid
  have P := C.group clean prior
  have clk := ((T t).counted (a.test_at hz).1 hz).trans a.third_clock
  change count (runs t) _ = _ at clk
  rw [rank_of hb,ite_eq_right np,Nat.add_zero,clk] at least
  have heard := enough hc ha hi hx hang hp ok T F a C P completed peers least
  have gap : C.marks.card < 3*(C.last+1) := by
    apply P.incomplete (Nat.succ_pos _) (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
    intro e mem same eq
    obtain ⟨w,hw,hg,lead,here,last⟩ := C.reverse mem (Nat.succ.inj eq)
    have eq := History.thread_inj w hw (by omega) (lead.trans a.lead.symm)
    subst w
    exact missing_exit hc ha hi hx hang hp ok (F t) a wait he last
  unfold History.Trace.Post.pollEvent at he
  have footprint : X.fp b = History.counter (t.2.1.val/3) := by
    obtain ⟨_,call⟩ := H.call t.1
    rw [fp_own he]
    simp only [Ev.fp,stateWord,History.counter,List.map_map]
    exact List.map_congr_left fun _ _ => call.byte 0 _
  exact spin hc ha hi hx hang hp ok P later he footprint heard gap

theorem progress
    (prior : ∀ (H : History S), ¬H.X.Failed →
      ∀ (T : ∀ t, H.Trace t) (_F : ∀ t, (T t).Finish) (κ : Fin S.launches.length),
      (∀ t : S.Thread, t.1.val < κ.val → H.Present t ∧ (T t).path.count = (T t).seq.full.length) →
      ∀ j < κ.val, Ready H.X j) :
    Progress hc ha := by
  intro runs E X D R G hi hx hang hp ok H clean κ prev later peers
  obtain ⟨T,completed⟩ := selected hc ha hi hx hang hp ok clean
  let F := fun t => Classical.choice (T t).finish
  refine ⟨rank runs X,?_⟩
  intro b t ht wait thread least
  subst κ
  have ready := prior H clean T F t.1 (fun w lt => completed w (prev w lt))
  exact resolve hc ha hi hx hang hp ok clean (H.uniform_flag clean) rfl peers wait thread least
    (poll_answer hc ha hi hx hang hp ok clean T F completed ready later peers wait least)

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.progress
