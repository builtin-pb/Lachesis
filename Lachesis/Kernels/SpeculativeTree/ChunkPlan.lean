import Kernels.SpeculativeTree.ChunkRun
import Kernels.SpeculativeTree.ChunkAligned
import Kernels.SpeculativeTree.ChunkReplies

/-! # The sixteen chunk meetings occur at the same sites across the block -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Warp

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {m i k j : Nat}

structure Plan (H : History S programs n calls) (t : S.Thread) where
  lane : Lane H t
  d : Trace
  grid : t.1.val%3 = 1
  fits : let x := calls (t.1.val/3)
    d.Fits x (batch x t) (chunk x t) t.2.2.val
  walk : let x := calls (t.1.val/3)
    lane.toTrack.Walk 0 (endStep x t) (S.prog.env t).code.length 16 [] (d.events x t)

theorem plan (H : History S programs n calls) (ht : t.1.val%3 = 1) (P : Lane H t) :
    ∃ Q : Plan H t, Q.lane = P := by
  obtain ⟨d,h,p⟩ := run H ht (T:=P.toTrack) P.start
  exact ⟨⟨P,d,ht,h,p⟩,rfl⟩

namespace Plan
variable (Q : Plan H t)
include Q

theorem meet_at (hm : m < 16) :
    let x := calls (t.1.val/3)
    meetAt x t m < endStep x t ∧ Q.lane.recd (meetAt x t m) = Q.d.meetRecord (S:=S) t m :=
  (Q.walk.path.record (Trace.mem_events.mpr
    (.inr (.inr (.inr (.inl ⟨m,hm,rfl,rfl⟩)))))).2

set_option maxHeartbeats 600000 in
theorem free (hm : m < 16) (hb : isBar m = false) : ¬Meet.IsBar (S:=S) t (site m) := by
  have hp : Nat.blt (site m) 293 = true := by interval_cases m <;> rfl
  have he := (H.chunk_text (t:=t) Q.grid).code hp
  rw [Meet.IsBar,he]
  interval_cases m <;> first | (cases hb; done) | intro h; cases h

theorem scheduled :
    Meet.Scheduled (fun _ _ => site) (fun _ => True) Q.lane := by
  apply Meet.complete Q.walk
  intro i hi
  obtain ⟨lt,eq⟩ := Q.meet_at hi
  refine ⟨_,lt,?_⟩
  unfold Trace.meetRecord at eq
  split at eq
  · exact Meet.barrier_slot eq rfl
  next h => exact Meet.ballot_slot eq rfl (Q.free hi (Bool.eq_false_iff.mpr h))

theorem issued (G : Transfers H)
    (present : ∀ u : S.Thread, u.1.val = t.1.val → H.Present u) :
    Q.lane.cut = (H.runs t).length := by
  classical
  let path := fun u => Classical.choice (H.of_issued u (Permit calls u))
  let P := Function.update path t Q.lane
  have ht (u : S.Thread) (hu : u.1.val = t.1.val) : u.1.val%3 = 1 := by rw [hu,Q.grid]
  have plans (u : S.Thread) (hu : u.1.val = t.1.val) :
      Meet.Scheduled (fun _ _ => site) (fun _ => True) (P u) := by
    obtain ⟨R,he⟩ := plan H (ht u hu) (P u)
    rw [← he]; exact R.scheduled
  have he := Meet.complete_prefix (sites:=fun _ _ => site) (cap:=fun _ => True)
    (fun u => Meet.Gate.ofPrefix (P u)) _ _ _ present (fun _ _ _ _ => trivial)
    (fun u hu _ => plans u hu)
    (fun u hu _ _ _ short => by
      obtain ⟨r,l,o,ins,hr,hit,fail⟩ := G.fail (ht u hu) (P u)
        (fun _ _ _ hit => present u hu hit) short
      exact ⟨r,l,o,ins,hr,hit,fun h _ => Bool.false_ne_true (h.symm.trans fail)⟩)
    _ t rfl rfl rfl rfl trivial
  change (P t).cut = _ at he
  rw [show P t = Q.lane from Function.update_self ..] at he
  exact he

theorem aligned (G : Transfers H)
    (present : ∀ u : S.Thread, u.1.val = t.1.val → H.Present u) :
    Q.lane.Aligned := by
  have h := Q.issued G present
  refine ⟨fun _ => h,?_⟩
  intro e i k x he
  obtain ⟨i',_,eq,hx⟩ := H.own he
  obtain rfl : i = i' := (Prod.mk.inj eq).2
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hx
  rw [h]
  exact (List.getElem?_eq_some_iff.mp hi).1

theorem actions (a : Q.lane.Aligned) {e : H.E} {y}
    (he : H.X.ev e = .own t (t,i) k y) :
    let x := calls (t.1.val/3)
    ∃ r, ∃ j : Nat, (i,r) ∈ Q.d.events x t ∧ (r.own[k]?).bind (·[j]?) = some y := by
  obtain ⟨j,hj⟩ := Q.lane.own a he
  rcases (Q.walk.path.at_step (Nat.zero_le i) ((a.seen he).trans_le (Meet.upper Q.walk))).2 with
    eq | hm
  · simp [eq] at hj
  · exact ⟨_,_,hm,hj⟩

end Plan
end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.Plan.aligned
