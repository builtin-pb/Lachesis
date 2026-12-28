import Kernels.FA4Backward.Main.ComputeValueCross
import Kernels.FA4Backward.Main.LoadReadEvidence
import Kernels.FA4Backward.Main.ForwardGate
import Kernels.FA4Backward.Main.ForwardSites

/-! # The arrival of a warp rendezvous pins down its sender's position

This works for prefixes. The sender need not have advanced past the
rendezvous. Count the offers in its prefix up to this particular event. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp Exec

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {t u : S.Thread} {m pc n i k j : Nat}
  {r : Record} {a : H.E} {x : Val} {s : Strength (Rd × Wr)} {l : Place}

/-- All lanes have an instruction at the same projected warp ordinal.
Their record ordinals may differ, for example across an election. -/
structure Scheduled (D : Setup S) (t : S.Thread) (m pc : Nat) (f : S.Thread → Nat) : Prop where
  active : Active D t
  each : ∀ u, SameWarp t u →
    (actions D u)[f u]? = some (.warpBarrier u pc) ∧ Named.slot D u (f u) = m

private theorem successful
    (sh : shape u (.warpBarrier u pc) m r)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc ⟨[l],.rmw s .rendezvousArrive none x⟩)) :
    ∃ v, r = ⟨syncEvs (S.prog.env u) {pc:=pc,meets:=m} full 0 true v,[]⟩ ∧
      k = 0 ∧ j = 1 := by
  obtain ⟨⟨v,rfl⟩,_⟩ := sh
  refine ⟨v,?_⟩
  simp only [sync] at hit ⊢
  split at hit
  · next ok =>
    rw [if_pos ok,List.append_nil]
    rcases k with _|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit ⊢
  rcases k with _|_|k <;> rcases j with _|_|j <;> simp [meetEv] at hit

variable {f : S.Thread → Nat} {name : H.E → Name S.Thread Place}

theorem Scheduled.arrival (sched : Scheduled D t m pc f)
    (path : Load.Evidence D H pos)
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (arr : H.X.Arrival (some 1,.meet (block t) (warp t) full m) a) :
    ∃ u, SameWarp t u ∧ (∃ v, Joined H u (pos u (f u)) m pc v) ∧
      Slots.laneOf H a = (S.prog.env u).lane ∧ name a = .own u (pos u (f u)) 0 1 := by
  obtain ⟨u,_,k,s,x,ev⟩ := arr
  obtain ⟨i,j,eq,nm,atJ⟩ := Prog.own_name named ev
  obtain ⟨r,hr,atOwn⟩ := Option.bind_eq_some_iff.mp atJ
  obtain ⟨st,hs,atEv⟩ := Option.bind_eq_some_iff.mp atOwn
  obtain ⟨o,ins,met⟩ := (Slots.named D H u r (List.mem_of_getElem? hr)).1 st
    (List.mem_of_getElem? hs) _ (List.mem_of_getElem? atEv) (.head _)
  obtain ⟨launch,cta,warpEq⟩ := Slots.loc hr met
  have hu : Active D u := ⟨launch⟩
  have same : SameWarp t u := ⟨sched.active.launch.trans launch.symm,cta.symm,warpEq.symm⟩
  obtain ⟨atU,rank⟩ := sched.each u same
  have present : H.Present u i := by rw [eq] at ev; exact ⟨a,_,_,ev⟩
  rcases (path.emb hu).observed hr present with quiet | ⟨b,act,y,ha,rfl,sh⟩
  · exact (quiet.noMeet met).elim
  obtain ⟨p,hp,_⟩ := Forward.checked sh.1 met
  have actual := location sh.1 met
  rw [Slots.slot_eq] at actual
  obtain rfl : m = y := (Loc.meet.inj (Prod.mk.inj actual).2).2.2.2
  have place : MeetR r ((S.prog.env u).meet full m) o ins := by
    rw [Slots.slot_eq,← actual]; exact met
  have ord := Named.ordinal (path.emb hu) present hr place
  obtain rfl : b = f u := Forward.slot_unique (y:=.check pc 0) ha hp atU rfl (ord.trans rank.symm)
  obtain rfl := Option.some.inj (ha.symm.trans atU)
  obtain ⟨v,rfl,rfl,rfl⟩ := successful sh.1 atOwn
  exact ⟨u,same,⟨v,hr⟩,by simp [Slots.laneOf,thOf,ev],nm⟩

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.Scheduled.arrival
