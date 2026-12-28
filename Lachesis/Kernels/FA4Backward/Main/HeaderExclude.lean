import Kernels.FA4Backward.Main.Basic
import Kernels.FA4Backward.Main.MoreAvoid
import Kernels.FA4Backward.Main.Cluster
import Kernels.FA4Backward.Main.Dispatch

/-! # Disjointness of the common prefix and the relay from the handle

The cluster barriers name round words. The register reallocation
rendezvous uses a workgroup word. All fresh barriers have an
eight-byte footprint wholly on one side of the published handle. -/

namespace Lachesis.Backward.Main
open Front Setup Script

set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc p k : Nat}

namespace Handle

theorem round_outside (h : Active D t) : ¬Protected ((S.prog.env t).round k) := by
  rw [Cluster.round_word h]
  rintro ⟨d,hd|hd|hd⟩
  · obtain ⟨j,_,eq⟩ := mem_sharedBytes.mp hd
    simp [FA4Causal.sm_eq,Cluster.word] at eq
  · simp [Alloc.hand,Cluster.word] at hd
  · simp [gate,Cluster.word] at hd

private theorem join_outside {l : Place} {ops : Told → Op Empty .thread}
    (ok : ¬Protected l) :
    Outside t (together t pc false (fun u => [[.acc ⟨[l],ops u⟩]])) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  refine sync_avoid ?_
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  intro e he
  obtain rfl := List.mem_singleton.mp he
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact ok

theorem send_outside (h : Active D t) {o : Wr} :
    Outside t (together t pc false (send t k o)) := by
  unfold send
  exact join_outside (round_outside h)

theorem recv_outside (h : Active D t) :
    Outside t (together t pc false (recv t k)) := by
  unfold recv
  exact join_outside (round_outside h)

theorem first_outside : Outside t (firstAction t) := by
  unfold firstAction regJoin
  apply join_outside
  rintro ⟨d,hd|hd|hd⟩
  · obtain ⟨j,_,eq⟩ := mem_sharedBytes.mp hd
    simp [FA4Causal.sm_eq] at eq
  · simp [Alloc.hand] at hd
  · simp [gate] at hd

theorem seed_outside {c : MbCount} (sep : p+8 ≤ 288 ∨ 292 ≤ p) :
    Outside t (fixed (seed t p c)) := by
  apply fixed_outside
  simpa [Avoid,seed,Ev.fp] using (shared_outside (c:=block t) sep)

end Handle

open Handle

set_option maxHeartbeats 1600000 in
theorem Init.basic (h : Active D t) : ∀ a ∈ Init.program D t, Basic D t a := by
  have empty : ∀ a ∈ ([] : List Act), Basic D t a := by simp
  unfold Init.program
  repeat' first
    | refine append_basic ?_ ?_
    | refine gate_basic ?_
    | refine picked_basic ?_
    | refine cons_basic ?_ ?_
    | exact empty
    | exact Basic.fence
    | exact Basic.send
    | exact Basic.recv
    | exact Basic.seed (by decide)

theorem header_basic (h : Active D t) (a : Act)
    (ha : a ∈ prologue D t ++ [firstAction t]) : Basic D t a := by
  suffices ∀ b ∈ prologue D t ++ [firstAction t], Basic D t b from this a ha
  unfold prologue
  refine append_basic (append_basic ?_ (append_basic ?_ (Init.basic h)))
    (one_basic Basic.first)
  · have start : Basic D t (fixed Entry.start) := Basic.start
    exact cons_basic start (cons_basic Basic.broadcast (cons_basic Basic.broadcast
      (one_basic Basic.broadcast)))
  unfold loader
  split
  · exact one_basic Basic.elect
  simp

theorem Relay.basic (_h : Active D t) (a : Act) (ha : a ∈ Relay.program D t) :
    Basic D t a := by
  unfold Relay.program Relay.actions at ha
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ha
  suffices ∀ b ∈ Relay.step D t i, Basic D t b from this a hit
  unfold Relay.step Relay.notifyPeer Relay.giveBack Relay.giveLocal
  refine cons_basic (Basic.poll (by decide)) ?_
  refine append_basic (append_basic (append_basic ?_ ?_) ?_) ?_
  · exact picked_basic (cons_basic Basic.fence (one_basic (Basic.signal (by decide))))
  · exact gate_basic (picked_basic (one_basic (Basic.signal (by decide))))
  · exact one_basic (Basic.poll (by decide))
  exact gate_basic (picked_basic (cons_basic Basic.fence (one_basic (Basic.signal (by decide)))))

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.header_basic
#print axioms Lachesis.Backward.Main.Relay.basic
