import Kernels.SpeculativeTree.ChunkSlotUse

/-! # The two reuse intervals of the low words and the exchange flags -/
namespace Lachesis.SpeculativeTree.Fine.Sends
open Front
open CoarseStage (crossing)
variable {S : Launches} {x : Batch} {t : S.Thread} {i j c y : Nat} {r : Record}
  {a : Access Location Empty .thread} {d : Reduction} {v u : Told} {p : Plan}
  {b : CoarseStage.Trace} {l : LaneScan} {w : WarpScan} {e : Proposals}

private theorem vector_not (hr : (i,r) ∈ vectorEvents x t c j) (h : Sends r a) : False := by
  unfold vectorEvents at hr
  dsimp only at hr
  split at hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact arguments hr h
      · cases List.mem_singleton.mp hr
        exact vector h
    split at hr
    · cases hr
    rcases List.mem_append.mp hr with hr|hr
    · exact arguments hr h
    · cases List.mem_singleton.mp hr
      exact vector h
  cases hr

private theorem front (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ frontEvents x t c y 0 d) (h : Sends r a) :
    Stamped x t y (reduced (coarsePlan b x t) x t c y d v) ((coarsePlan b x t).count+i) a := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · cases List.mem_singleton.mp hr; exact h.read.elim
      exact (vector_not hr h).elim
    simp only [scalarEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact h.read.elim
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
      cases eq
      exact h.ballot.elim
    obtain ⟨rfl,hv⟩ := publish hr h
    exact .plain (Window.sum hc) (.sum hc (show t.2.2.val/32 < 32 by omega)) hv
  cases List.mem_singleton.mp hr
  exact h.barrier.elim

theorem reduce (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (reduced (coarsePlan b x t) x t c y d v).events) (h : Sends r a)
    (base : (i,r) ∈ b.events x t → Stamped x t y (coarsePlan b x t) i a) :
    Stamped x t y (reduced (coarsePlan b x t) x t c y d v) i a := by
  simp only [reduced,Plan.mem_add] at hr
  rcases hr with ((hr|⟨k,hr,rfl⟩)|⟨k,hr,rfl⟩)|⟨k,hr,_⟩
  · exact (base hr).earlier.earlier.earlier
  · exact front hc hu hr h
  · rcases List.mem_append.mp hr with hr|hr
    · split at hr
      next ht =>
        rcases List.mem_append.mp hr with hr|hr
        · exact (gather hr h).elim
        cases List.mem_singleton.mp hr
        exact .plain (Window.total hc ht) (.total hc) h.one
      cases hr
    cases List.mem_singleton.mp hr
    exact h.barrier.elim
  cases List.mem_singleton.mp hr
  exact h.read.elim

theorem scan (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (scanned (reduced p x t c y d v) x t c l w).events) (h : Sends r a)
    (base : (i,r) ∈ (reduced p x t c y d v).events → Stamped x t y (reduced p x t c y d v) i a) :
    Stamped x t y (scanned (reduced p x t c y d v) x t c l w) i a := by
  simp only [scanned,Plan.mem_add] at hr
  rcases hr with ((hr|⟨k,hr,rfl⟩)|⟨k,hr,rfl⟩)|⟨k,hr,_⟩
  · exact (base hr).earlier.earlier.earlier
  · rcases LaneScan.mem.mp hr with ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨rfl,rfl⟩|⟨_,rfl⟩
    · exact h.ballot.elim
    · exact h.ballot.elim
    · exact h.ballot.elim
    · exact .plain (Window.lane hc) (.warp hc (show t.2.2.val/32 < 32 by omega)) h.one
    exact h.barrier.elim
  · rcases WarpScan.mem.mp hr with ⟨low,⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨rfl,rfl⟩⟩|⟨_,rfl⟩
    · exact h.read.elim
    · exact h.ballot.elim
    · exact h.ballot.elim
    · exact .plain (Window.warp hc low) (.carry hc low) h.one (fun _ => rfl)
    exact h.barrier.elim
  cases List.mem_singleton.mp hr
  exact h.read.elim

theorem compare (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (compared (scanned p x t c l w) x t c u v).events) (h : Sends r a)
    (base : (i,r) ∈ (scanned p x t c l w).events → Stamped x t y (scanned p x t c l w) i a) :
    Stamped x t y (compared (scanned p x t c l w) x t c u v) i a := by
  simp only [compared,Plan.mem_add] at hr
  rcases hr with (hr|⟨k,hr,rfl⟩)|⟨k,hr,_⟩
  · exact (base hr).earlier.earlier
  · simp only [flagEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · exact .plain (Window.flag hc) (.flag hc hu) h.one
    exact h.barrier.elim
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · cases hr
    cases List.mem_singleton.mp hr
    exact h.read.elim
  cases List.mem_singleton.mp hr
  exact h.barrier.elim

theorem propose (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (proposed (compared p x t c u v) x t c e).events) (h : Sends r a)
    (base : (i,r) ∈ (compared p x t c u v).events → Stamped x t y (compared p x t c u v) i a) :
    Stamped x t y (proposed (compared p x t c u v) x t c e) i a := by
  rcases Plan.mem_add.mp hr with hr|⟨k,part,rfl⟩
  · exact (base hr).earlier
  rcases Proposals.cases hc hu part with ⟨_,rfl⟩ | ⟨_,lt,z,b,_,_,rfl⟩
  · exact h.barrier.elim
  rw [Nat.zero_add] at lt
  exact ⟨8,.word 2048,_,Window.atomic hc lt,h.one,.minimum ⟨c,hc⟩⟩

end Lachesis.SpeculativeTree.Fine.Sends
