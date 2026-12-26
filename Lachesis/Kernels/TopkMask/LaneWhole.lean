import Kernels.TopkMask.LaneLeader
import Kernels.TopkMask.LaneResolve

/-! # Completed and incomplete leader traces in a stall -/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
set_option Elab.async false
variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record} {t : S.Thread} {i u : Nat} {b : E}
    (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)

theorem selected (clean : ¬G.Failed) :
    let H := History.done hc ha hi hx hang hp ok
    ∃ T : ∀ t, H.Trace t, ∀ t, X.Ended D t →
      H.Present t ∧ (T t).path.count = (T t).seq.full.length := by
  let H := History.done hc ha hi hx hang hp ok
  have one (t : S.Thread) : ∃ T : H.Trace t, X.Ended D t →
      H.Present t ∧ T.path.count = T.seq.full.length := by
    by_cases done : X.Ended D t
    · obtain ⟨e,de,_,_,he⟩ := exit_of_ended H hi hx done
      obtain ⟨_,_,_,hn,_⟩ := hx.upTo
      obtain ⟨_,_,rfl,_,_⟩ := Prog.own_name hn he
      have ga := hp.own (x := ⟨e,de⟩) he
      obtain ⟨T,full⟩ := H.terminal clean ga
      exact ⟨T,fun _ => ⟨(H.exit_last ga).1,full⟩⟩
    obtain ⟨T⟩ := H.trace t
    exact ⟨T,fun d => (done d).elim⟩
  choose T h using one
  exact ⟨T,h⟩

theorem missing_exit {T : (History.done hc ha hi hx hang hp ok).Trace t}
    (F : T.Finish) (a : T.Post i u) (wait : X.WaitsAt D b)
    (hb : X.ev b = .own t (t,T.path.pos (a.index+2)) 1 a.pollEvent)
    {e : {e // D e}}
    (he : G.ev e = .own t (t,T.path.pos (T.seq.endPos+2)) 0 F.markEvent) : False := by
  have seen := (T.exact_at he (T.reset_get (F.mark_get a.lead)) rfl).1
  have before := a.precedes (T.before_reset he seen)
  obtain ⟨_,_,_,_,ro,_⟩ := hx.upTo
  have po := Prog.po_own ro hb (hp.own_iff.mp he) (.inl (T.path.inc (by omega)))
  exact wait.1 (hang.before (fun _ _ _ => hx.upTo.po_trans) _ _ e.property po)

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.selected
#print axioms Lachesis.TopkMask.Lane.missing_exit
