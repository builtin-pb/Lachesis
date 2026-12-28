import Kernels.FA4Backward.Main.NamedListing

/-! # Only the five participant intervals can touch a CTA barrier -/

namespace Lachesis.Backward.Main.Named.Site
open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc i j : Nat}

private theorem reads {x : Bool} : ∀ a ∈ Compute.Stats.actions t x i, Site t a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .plain

private theorem stores : ∀ a ∈ Compute.writes t i, Site t a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .plain

private theorem signal : ∀ a ∈ Compute.signalPair D t pc i, Site t a :=
  pick (single .plain)

private theorem scores (h : 4 ≤ warp t ∧ warp t < 12) :
    ∀ a ∈ Compute.probabilities D t i, Site t a := by
  unfold Compute.probabilities
  refine cat (cat (cat (cat ?_ ?_) ?_) ?_) ?_
  · exact head .plain (head .plain (single .plain))
  · exact head .tcLoad (single .tcLoad)
  · exact skip (cat (head .tcWait (head .plain (head .warpBarrier (head .plain (single .plain))))) (pick (single .plain)))
  · exact cat (cat (cat reads (head .tcWait (head .plain
      (head (three h) (head .plain (single .tcStore)))))) reads) (single .tcStore)
  exact cat (cat (head .tcWait (head .plain (head (three h) (head .plain (single .plain))))) signal)
    (skip (single .plain))

private theorem turn (h : 4 ≤ warp t ∧ warp t < 12) :
    ∀ a ∈ Compute.iteration D t i, Site t a := by
  unfold Compute.iteration
  refine cat (cat (cat (cat (cat (scores h) ?_) ?_) ?_) stores) ?_
  · exact cat (cat (cat (head .plain (head .plain (single .plain)))
      (head .tcLoad (head .tcWait (head .plain (head (three h) (single .plain)))))) reads)
      (single .tcStore)
  · exact cat (cat (cat (cat (cat (head .tcLoad (head .tcWait (single (three h))))
      reads) (single .tcStore)) (head .plain (single .plain))) (skip stores)) (skip stores)
  · exact cat (head .tcWait (head .plain (head .warpBarrier (head .plain (single .plain))))) signal
  exact cat (cat (single (three h)) (skip (single .plain)))
    (skip (head .plain (head .plain (head .plain (single .plain)))))

theorem compute (D : Setup S) (h : 4 ≤ warp t ∧ warp t < 12) :
    ∀ a ∈ Compute.program D t, Site t a :=
  cat (head (five (by omega)) (head .broadcast (single .broadcast)))
    (cat (loop (fun _ => turn h)) (final D h))

theorem loader (D : Setup S) (t : S.Thread) : ∀ a ∈ Load.program D t, Site t a := by
  unfold Load.program Load.actions
  refine cat ?_ (cat (loop (f:=Load.step D t) fun i => ?_) ?_)
  all_goals
    dsimp only [Load.start,Load.step,Load.drain]
    repeat' first
      | refine cat ?_ ?_
      | exact pick (single .plain)
      | refine head .plain ?_
      | exact single .broadcast
      | exact empty

theorem relay (D : Setup S) (t : S.Thread) : ∀ a ∈ Relay.program D t, Site t a :=
  loop (f:=Relay.step D t) fun _ => head .plain
    (cat (cat (cat (pick (head .plain (single .plain))) (skip (pick (single .plain))))
      (single .plain)) (skip (pick (head .plain (single .plain)))))

private theorem bundle {p : Nat → Product t} :
    ∀ a ∈ Chunks.eight D t pc p, Site t a := by
  refine pick ?_
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .plain

private theorem pair : ∀ a ∈ Chunks.dq D t i j, Site t a :=
  loop (f:=Chunks.dqIssue D t i j) fun _ => pick (single .plain)

private theorem cycle : ∀ a ∈ Issuer.turn D t i, Site t a := by
  unfold Issuer.turn Issuer.a1114 Issuer.a1208 Issuer.a1398
  repeat' first
    | exact pair
    | refine cat ?_ ?_
    | exact bundle
    | exact pick (single .plain)
    | exact single .plain
    | refine head .broadcast ?_

theorem issuer (D : Setup S) (h : warp t = 12) : ∀ a ∈ Issuer.program D t, Site t a := by
  have hf := show warp t < 13 by omega
  refine cat (cat (cat ?_ ?_) ?_) (single .plain)
  · exact head .take (head (five hf) (single .load))
  · unfold Issuer.leg
    split
    case isFalse =>
      have vote {p q i : Nat} {r : Bool} : ∀ a ∈ Issuer.Odd.report D t p q i r, Site t a := by
        refine head .plain (pick (cat ?_ (single .plain)))
        cases r
        · exact empty
        exact single .plain
      exact cat (cat (cat (cat vote vote) vote) (loop (f:=Issuer.Odd.step D t)
        fun _ => cat (cat vote vote) vote)) vote
    unfold Issuer.products Issuer.warm Issuer.a1446
    refine cat ?_ (head .plain (cat (loop fun _ => cycle) ?_))
    all_goals
      repeat' first
        | exact pair
        | refine cat ?_ ?_
        | exact bundle
        | exact pick (single .plain)
        | refine head .plain ?_
        | refine head .broadcast ?_
        | exact empty
  exact head .stop (head (five hf) (head .plain (head .plain (head .broadcast
    (head .plain (head .plain (head .plain (single .give))))))))

theorem all (D : Setup S) (t : S.Thread) : ∀ a ∈ actions D t, Site t a := by
  rw [actions,← List.singleton_append,← List.append_assoc]
  refine cat (common D t) ?_
  unfold role
  split
  · exact reduce D (by omega)
  split
  · exact compute D (by omega)
  split
  · exact issuer D (by omega)
  split
  · exact cat (loader D t) (single .plain)
  split
  · exact cat (relay D t) (single .plain)
  exact single .plain

end Lachesis.Backward.Main.Named.Site
#print axioms Lachesis.Backward.Main.Named.Site.all
