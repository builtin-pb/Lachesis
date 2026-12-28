import Kernels.SpeculativeTree.ChunkRoute
import Kernels.SpeculativeTree.FinePhaseFinish
import Kernels.SpeculativeTree.FinePhaseSites

/-! # The final scan's phase-by-phase cuts at a common meeting number -/
namespace Lachesis.SpeculativeTree.Fine
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}

namespace Plans
variable (P : Plans H)

noncomputable def gate (u : S.Thread) : Meet.Gate H u :=
  if hu : u.1.val%3 = 2 then (P.atThread u hu).lane.gate (P.atThread u hu).walk
  else Meet.Gate.ofPrefix (Classical.choice (H.of_issued u (fun _ => True)))

theorem gate_final (ht : t.1.val%3 = 2) :
    P.gate t = (P.atThread t ht).lane.gate (P.atThread t ht).walk := by
  unfold gate; rw [dite_eq_left ht]

def matched (t : S.Thread) (l : Location) (ins : Offers) : Prop := Meet.Match P.gate t l ins

theorem matching (ht : t.1.val%3 = 2) {l : Location} {ins : Offers}
    (h : P.matched t l ins) (q : Fin 32) :
    ∃ u : S.Thread, ∃ hu : u.1.val%3 = 2, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
    u.2.2.val/32 = t.2.2.val/32 ∧ (S.prog.env u).lane = q ∧
    ∃ i ≤ (P.atThread u hu).lane.cut, i < (H.runs u).length ∧
    ∃ x a, MeetR ((P.atThread u hu).lane.recd i) l x a ∧ ins q = some x := by
  obtain ⟨u,hk,hc,hw,lane,i,hi,ilen,x,a,off,hx⟩ := h q
  have hu : u.1.val%3 = 2 := by rw [hk,ht]
  rw [P.gate_final hu] at hi off
  exact ⟨u,hu,hk,hc,hw,lane,i,hi,ilen,x,a,off,hx⟩

def objection (t : S.Thread) (ht : t.1.val%3 = 2) : Prop :=
  ∃ r l o ins, (H.runs t)[(P.atThread t ht).lane.cut]? = some r ∧
    (r.own[0]?).bind (·[0]?) = some (.meet l o ins) ∧
    (r.fails = false → P.matched t l ins → False)

theorem same_warp (ht : t.1.val%3 = 2)
    (regular : ∀ {u : S.Thread} (hu : u.1.val%3 = 2) i,
      i < ((P.atThread u hu).d.plan (calls (u.1.val/3)) u).count →
      Meet.Regular (S:=S) (sites calls u.2.1.val) u ((P.atThread u hu).lane.recd i))
    (present : ∀ u : S.Thread, u.1.val = t.1.val → H.Present u)
    (cap : Nat → Prop) (down : ∀ i j, i ≤ j → cap j → cap i)
    (ok : ∀ (u : S.Thread) (hu : u.1.val%3 = 2), u.1 = t.1 → u.2.1.val = t.2.1.val →
      u.2.2.val/32 = t.2.2.val/32 →
      let Q := P.atThread u hu
      cap (Q.lane.state Q.lane.cut).meets →
      Q.lane.cut < (H.runs u).length → P.objection u hu)
    (hc : let Q := P.atThread t ht; cap (Q.lane.state Q.lane.cut).meets) :
    (P.atThread t ht).lane.cut = (H.runs t).length := by
  have plans (u : S.Thread) (hk : u.1.val = t.1.val) (hb : u.2.1.val = t.2.1.val) :
      Meet.Gate.Scheduled (sites calls t.2.1.val) cap (P.gate u) := by
    have hu : u.1.val%3 = 2 := by rw [hk,ht]
    rw [P.gate_final hu,← hb]
    exact (P.atThread u hu).lane.scheduled (P.atThread u hu).walk (regular hu) cap
  have eq := Meet.complete_prefix P.gate _ _ _ present down plans (by
    intro u hk hb hw
    have hu : u.1.val%3 = 2 := by rw [hk,ht]
    unfold Meet.Bad
    rw [P.gate_final hu]
    exact ok u hu (Fin.ext hk) hb hw) _ t rfl rfl rfl rfl
  rw [P.gate_final ht] at eq
  exact eq hc

end Plans
end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.Plans.same_warp
