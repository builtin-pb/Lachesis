import Kernels.TopkMask.LaneHere
import Kernels.TopkMask.LaneEndpoint
import Kernels.TopkMask.LaneEnded

/-! # Every peer of a least-ranked collective has arrived

If the peer exited, its participation follows from the meeting
count at exit. A stopped peer with a higher meeting count has
participated too. At the same meeting a rank comparison gives the
stage and supplies the arrival in that very instruction.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
variable {S : Launches} {t u : S.Thread} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record} {i d : Nat} {l : Option Nat × Loc} {o : Offer} {y : Offers}

theorem peer (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)
    (clean : ¬G.Failed) (flag : (History.done hc ha hi hx hang hp ok).UniformFlag)
    {e : {e // D e}} (he : G.ev e = .own t (t,i) 0 (.meet l o y))
    (hl : u.1 = t.1) (hb : u.2.1.val = t.2.1.val)
    (status : X.Ended D u ∨ ∃ b, X.WaitsAt D b ∧ X.thOf b = some u)
    (pos : 0 < d)
    (least : ∀ b, X.WaitsAt D b → X.thOf b = some u →
      3 * count (runs t) i + d ≤ rank runs X b) :
    let H := History.done hc ha hi hx hang hp ok
    let m := count (runs t) i
    WarpAt H u m ∧ (2 ≤ d → IsBar (Sites.sites t m) →
      CtaAt H u (barriersBefore (Sites.sites t) m)) := by
  let H := History.done hc ha hi hx hang hp ok
  have h := H.aligned clean
  let m := count (runs t) i
  have past (j : Nat) (p : Previous H u j) (lt : m < count (runs u) j) :
      WarpAt H u m ∧ (2 ≤ d → IsBar (Sites.sites t m) →
        CtaAt H u (barriersBefore (Sites.sites t) m)) := by
    rw [← Sites.same u t hl hb]
    exact ⟨h.earlier p lt,fun _ line => h.earlier_cta p lt line⟩
  rcases status with done|⟨b,wait,ht⟩
  · obtain ⟨a,da,q,k,ha⟩ := exit_of_ended H hi hx done
    obtain ⟨_,_,_,hn,_⟩ := hx.upTo
    obtain ⟨j,_,rfl,_,_⟩ := Prog.own_name hn ha
    have ga := hp.own (x := ⟨a,da⟩) ha
    exact past j (Previous.event ga) (flag.longer clean hl.symm hb.symm he ga)
  obtain ⟨j,k,z,x,v,a,hb',ho,hv,ga⟩ := stage H hx hp wait ht
  have le := least b wait ht
  rw [rank_of hb'] at le
  change 3*m + d ≤ _ at le
  by_cases lt : m < count (runs u) j
  · exact past j (Previous.event ga) lt
  have posted : Posted runs u j := by
    by_contra np
    rw [ite_eq_right np] at le
    omega
  rw [ite_eq_left posted] at le
  have eq : m = count (runs u) j := by split at le <;> omega
  obtain ⟨hw,hk⟩ := h.here hb' ho wait.2.1 posted (at_wait hx hp wait hb')
  dsimp only
  change WarpAt H u m ∧ (2 ≤ d → IsBar (Sites.sites t m) →
    CtaAt H u (barriersBefore (Sites.sites t) m))
  rw [eq,←Sites.same u t hl hb]
  refine ⟨hw,fun hd _ => ?_⟩
  rcases hk with ⟨rfl,_⟩|⟨_,_,arr,_⟩
  · rw [ite_eq_left rfl] at le
    omega
  · exact arr

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.peer
