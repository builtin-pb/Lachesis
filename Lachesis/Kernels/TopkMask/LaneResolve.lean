import Kernels.TopkMask.LanePeer
import Kernels.TopkMask.LaneAnswer

/-! # Reducing the least-ranked wait to a counter poll -/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    {runs : S.Thread → List Record}

theorem resolve (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted)
    (clean : ¬G.Failed) (flag : (History.done hc ha hi hx hang hp ok).UniformFlag)
    {κ : Fin S.launches.length} {t : S.Thread} {b : E}
    (bk : t.1 = κ)
    (peers : ∀ u : S.Thread, u.1 = κ →
      X.Ended D u ∨ ∃ a, X.WaitsAt D a ∧ X.thOf a = some u)
    (wait : X.WaitsAt D b) (ht : X.thOf b = some t)
    (least : ∀ c, ∀ u : S.Thread, u.1 = κ → X.WaitsAt D c → X.thOf c = some u →
      rank runs X b ≤ rank runs X c)
    (spin : ∀ {i k x}, X.ev b = .own t (t,i) k x → ¬Posted runs t i → ¬X.Blocked D G b) :
    ¬X.Blocked D G b := by
  let H := History.done hc ha hi hx hang hp ok
  obtain ⟨i,k,j,x,y,e,hb,ho,hy,he⟩ := stage H hx hp wait ht
  by_cases posted : Posted runs t i
  · obtain ⟨_,alts⟩ :=
      (H.aligned clean).here hb ho wait.2.1 posted (at_wait hx hp wait hb)
    rw [rank_of hb,ite_eq_left posted] at least
    obtain ⟨l,o,z,hz⟩ := posted
    obtain rfl := Option.some.inj (hy.symm.trans hz)
    have all (u : S.Thread) (hl : u.1 = t.1) (hc' : u.2.1.val = t.2.1.val) :=
      peer hc ha hi hx hang hp ok clean flag he hl hc' (peers u (hl.trans bk))
        (d := if k=1 then 1 else 2) (by split <;> decide)
        (fun c => least c u (hl.trans bk))
    rcases alts with ⟨rfl,v,rfl⟩|⟨rfl,line,_,idx,v,hr⟩
    · refine AnswersLast.not_blocked (answers H hx hang hp ok hb ?_)
      intro u hl hc' hw
      obtain ⟨a,p,w,h⟩ := (all u hl hc').1
      have loc : (S.prog.env u).meet full (count (runs t) i) =
          (S.prog.env t).meet full (count (runs t) i) := by
        rw [History.meet,History.meet,hc',hw,congrArg Fin.val hl]
      have ha := hp.own_iff.mp h
      rw [loc] at ha
      exact ⟨a.val,_,_,_,_,a.property,ha⟩
    · refine AnswersLast.not_blocked (bar_answers hc ha hi hx hang hp ok wait hb hr ?_)
      dsimp only
      intro u hl hc'
      obtain ⟨a,p,w,h,bar,eq⟩ := (all u hl hc').2 (by decide) line
      exact ⟨a.val,p,w,a.property,hp.own_iff.mp h,bar,eq.trans idx.symm⟩
  · exact spin hb posted

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.resolve
