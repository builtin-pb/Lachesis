import Proofs.Kit.Barriers.Dispatch.Mailbox
import Proofs.Kit.Barriers.Phase.Packets
import Proofs.FA4Clc.Steer.Ready
import Proofs.FA4Clc.Steer.Proposals

/-!
# The response words form one stream even before agreeing on work

Both entry meetings, the 16-byte completion and its return are kept.
The epoch of a tile is the only state needed beyond the entry.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow.Barriers Exec.Protocol

def cues : Factor Cut (Option Bool) where
  keep
    | .bar i => i == 0
    | .mb b => counters.contains b
  state
    | .boot | .exit => none
    | .inner i _ | .outer i _ => some (i == 1)

def response : Mailbox := ⟨2352,2336⟩
def input (win : Bool) := (lane win 0 routes).inp

def check (d : KDecoded) := audit d fun p g states =>
  steering d g && response.check input d p && cues.extra description budget (fun a qs =>
  description.crew.startup .boot 0 1 counters a qs &&
    [none,some false,some true].all (recycle a (.mb 2336) (.mb 2344) 14 16)) p g states

theorem projected {d : KDecoded} (unpaired : d.paired = false) (h : check d) :
    ∃ g, Checked d g ∧ steering d g ∧ ∃ a, cues.Free description d g a ∧
      Startup description.crew .boot a 0 1 counters ∧ ExpectSkippable g ∧ response.Accepted input d ∧
      Recycle a (.mb 2336) (.mb 2344) 14 16 := by
  obtain ⟨g,ready,p,states,hp,bc,test⟩ := checked unpaired h
  obtain ⟨part,test⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨steer,area⟩ := Bool.and_eq_true_iff.mp part
  simp only [Factor.extra,Bool.and_eq_true,List.all_eq_true] at test
  have sub := Factor.sound test.1.1
  have links : Recycle (cues.graph g states) (.mb 2336) (.mb 2344) 14 16 := by
    apply Recycle.accept
    intro q
    apply test.1.2.2 q
    rcases q with _ | (_|_) <;> simp
  refine ⟨g,ready,steer,_,⟨sub,_,p,_,hp,bc,test.2⟩,Crew.startup_ok test.1.2.1,?_,
    ⟨p,(program hp).1,bc,area⟩,links⟩
  intro xs x path mem word n act needed
  exact (by decide : ¬(16 : Int) ≤ 0)
    (needed (sub.only rfl links.sender path mem word act) n 1 16 act)

end Lachesis.FA4Clc.Proof
