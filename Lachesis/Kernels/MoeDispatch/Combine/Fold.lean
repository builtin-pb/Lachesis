import Kernels.MoeDispatch.Combine.Choose
import Kernels.MoeDispatch.Combine.Announce
import Kernels.MoeDispatch.Meeting

/-! # The path following publication of the compacted row list -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow
open AllReduce (sharedBytes)

def finish (u n i : Nat) := startLoop n i + cost n * trips u

def activity (κ x : Nat) (C : Calls) (j r : Nat) (d : Rows)
    (u i : Nat) (v : Nat → Vector) (f : Bool) : Actions :=
  [(i+3,countRead κ x d.count)] ++
    vectors κ x C j r d u (startLoop d.count i) (trips u) v ++
    trigger (finish u d.count i+1) f ++
    [(finish u d.count i+2,⟨[[.exit]],[]⟩)]

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {i j m r u : Nat} {d : Rows}

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem fold (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j))
    (hcount : Known good (sharedBytes t.1.val t.2.1.val countName 0 4) d.count)
    (hs : Sources good t.1.val t.2.1.val C j r d)
    (hx : t.2.1.val < C.rows j r) (hu : u < 256)
    (p : T.Walk i i 103 m (atCount (output C j r t.2.1.val) u) []) :
    ∃ (v : Nat → Vector) (f : Bool), (∀ k < trips u, (v k).correct d.count) ∧
      T.Walk i (finish u d.count i+3) (S.prog.env t).code.length m []
        (activity t.1.val t.2.1.val C j r d u i v f) := by
  have p := choose H h hc hu hd.size hcount p
  obtain ⟨v,hv,q⟩ := loop H h hc hr hj hd hs hx hu p.resume (trips u) le_rfl
  have he : ¬ u+256*trips u < 896 := fun lt => Nat.lt_irrefl _ ((cover u hu _).mpr lt)
  rw [ite_eq_right he] at q
  have same : combineText.line (lastPC d.count) = (none,.bra Site.combineTrigger) := by
    unfold lastPC; split <;> rfl
  have q := (p.join q).jump h (by unfold lastPC; split <;> rfl) same
  obtain ⟨f,q⟩ := q.launchDependents h rfl rfl
  exact ⟨v,f,hv,q.exit h rfl rfl⟩

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.fold
