import Kernels.FA4Backward.Main.LoadReadStatFree

/-! # The compute barrier precedes the release of each statistics buffer -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


open Compute (stage3 untilGate)

theorem stat_near (D : Setup S) (t : S.Thread) (i : Nat)
    (kind : z = .log ∨ z = .dot) (lane0 : lane t = 0) :
    stage3 D t i (statGate z) < z.sendAt false D t i 0 := by
  rcases kind with rfl|rfl
  · change (statBook D t).baseAt i + (Compute.toGate D t i).length <
      (statBook D t).baseAt i + ((Compute.probabilities D t i).length - 1)
    simp only [Compute.toGate,Compute.beforeFlush,Compute.probabilities,Compute.notify,
      Compute.a2358,Compute.releaseRow,gate,lane0,List.length_append,List.length_cons,
      List.length_nil,↓reduceIte]
    omega
  change (statBook D t).baseAt i + (untilGate D t i 4).length <
    (statBook D t).baseAt i + (Feed.dot.sendBack D t i)
  simp only [untilGate,Feed.sendBack,List.length_append,List.length_cons,List.length_nil]
  omega

theorem stat_seat (hw : 4 ≤ warp t ∧ warp t < 12) : Named.Seat t 3 := by
  unfold warp at hw
  exact ⟨by decide,show 128 ≤ tid t by omega,show tid t < 128+256 by omega⟩

theorem stat_bridge (path : Evidence D H pos) (r : StatUse D H pos t z i x)
    (hu : Active D u) (cta : block t = block u) (hw : warp u = 4) (lane0 : lane u = 0)
    (turn : i < work D u)
    (own : H.X.ev y = .own u (u,pos u (z.sendAt false D u i 0)) 0 (.acc
      ⟨sharedBytes (block u) (z.ready+8) 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩)) :
    H.X.BasePath x y := by
  have hk : statGate z < 5 := by rcases r.kind with rfl|rfl <;> decide
  have role : 4 ≤ warp u ∧ warp u < 12 := by omega
  have send : Named.Tag D t 3 (stage3 D t i (statGate z)) true :=
    ⟨nofun,_,Compute.stage3_at r.role r.turn hk⟩
  have test : Named.Tag D u 3 (stage3 D u i (statGate z)) true :=
    ⟨nofun,_,Compute.stage3_at role turn hk⟩
  obtain ⟨e,w,arrive,tail⟩ := path.publishes r.active hu cta (stat_seat r.role) (stat_seat role)
    send test (by rw [Compute.stage3_phase r.role r.turn hk,Compute.stage3_phase role turn hk])
    own (by simp [tcgen05,own]) (stat_near _ _ _ r.kind lane0)
  obtain ⟨n,_,_,_,_,before,_,_,_,read⟩ := r.read
  have lt : n < stage3 D t i (statGate z) := by omega
  have edge := CausalPo.ordinary (H.po read arrive (.inl ((path.emb r.active).mono lt)))
    (by simp [tcgen05,read]) (by simp [tcgen05,arrive,Named.arrive])
  exact edge.base.trans tail

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.stat_bridge
