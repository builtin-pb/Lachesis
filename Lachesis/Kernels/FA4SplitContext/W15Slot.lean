import Kernels.FA4SplitContext.W15Position

/-! # The only data writes of W15

Before reaching F642 a lane can only update the bookkeeping words
of its rendezvous, barrier or warpgroup. The remaining data writes
are the single increment, four mailbox words and two arrivals. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Tile
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {x : Entry Location} {pc b j n : Nat} {fp : List Location}

def Quiet (x : Entry Location) : Prop :=
  ∀ m r, x.shape m r → ∀ y, Ev.acc y ∈ r.own.flatten → y.op.writes →
    y.fp.length = 1 ∧ ∀ c o, (some 1,Loc.byte "__dynamic_shmem__0" (some (c,none)) o) ∉ y.fp

theorem Quiet.read {v} : Quiet (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩ a h; simp at h; subst a; simp [Op.writes]

theorem Quiet.twins {l r v y} : Quiet (Prepare.twins pc l r v y) := by
  rintro _ _ ⟨_,_,rfl⟩ a h; simp at h; rcases h with rfl|rfl <;> simp [Op.writes]

theorem Quiet.exchange {v} : Quiet (Prepare.exchange (S.prog.env t) pc v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,History.meet]

theorem Quiet.barrier : Quiet (Prepare.barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,barEvs,History.meet,History.bar]

theorem Quiet.adjust {k x y} :
    Quiet (Tile.adjust (S.prog.env t) pc (k,.wg x y)) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,History.meet]

theorem Quiet.init : Quiet (initFence pc) := by
  rintro _ _ rfl
  simp

theorem Quiet.observe {parity} : Quiet (Tile.observe pc fp parity) := by
  rintro _ _ ⟨_,_,rfl⟩ a h
  simp at h; rcases h with rfl|rfl <;> simp [Op.writes]

theorem Quiet.leave : Quiet Tile.leave := by
  rintro _ _ rfl
  simp

theorem Quiet.start : Quiet Tile.start := by
  rintro _ _ rfl
  simp

set_option maxHeartbeats 1000000 in
theorem quiet_opening (hx : x ∈ Tile.opening c t) : Quiet x := by
  simp only [Tile.opening,Tile.arguments,Tile.prologue,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false] at hx
  repeat' first
    | have eq : x = _ := hx; subst x; first
      | exact Quiet.read | exact Quiet.twins | exact Quiet.start | exact Quiet.exchange
      | exact Quiet.barrier | exact Quiet.adjust | exact Quiet.init
    | rcases hx with hx|hx

theorem quiet_loads {r b} (hx : x ∈ Tile.loads (S.prog.env t) (words c p.ℓ) r c b) :
    Quiet x := by
  unfold Tile.loads at hx
  rcases List.mem_append.mp hx with h|h
  · unfold fetch at h
    split at h <;> simp at h
    subst x; exact Quiet.read
  rcases List.mem_cons.mp h with rfl|h
  · exact Quiet.exchange
  unfold requestCount at h
  split at h <;> simp at h
  subst x; exact Quiet.read

theorem quiet_rounds {step v} (hx : x ∈ Tile.rounds (S.prog.env t) pc step v) :
    Quiet x := by
  simp only [Tile.rounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Quiet.exchange

theorem quiet_initial
    (hx : x ∈ initScan (S.prog.env t) c (words c p.ℓ) (Tile.params t)) : Quiet x := by
  simp only [initScan,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl|h|rfl|h
  · exact Quiet.read
  · exact quiet_loads h
  · exact Quiet.read
  exact quiet_rounds h

theorem quiet_choices
    (hx : x ∈ Tile.choices (S.prog.env t) c (Tile.params t) b) : Quiet x := by
  simp only [Tile.choices,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|rfl|rfl|rfl <;> first | exact Quiet.read | exact Quiet.exchange | skip
  unfold Tile.prior at h
  split at h <;> simp at h
  subst x; exact Quiet.exchange

theorem quiet_finish
    (hx : x ∈ Tile.finishScan (S.prog.env t) c (words c p.ℓ) (Tile.params t) b j) :
    Quiet x := by
  simp only [Tile.finishScan,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|h|rfl
  · exact Quiet.exchange
  · exact quiet_loads h
  · exact quiet_rounds h
  exact Quiet.read

theorem quiet_idle (hx : x ∈ Tile.resting c p t) : Quiet x := by
  simp only [Tile.resting,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|rfl|rfl
  · exact quiet_opening h
  · exact quiet_initial h
  · exact Quiet.observe
  exact Quiet.leave

inductive Slot (c : Call) (p : Launched) (cta j : Nat) (x : Entry Location) : Prop where
  | quiet (h : Quiet x)
  | increment (eq : x = Tile.increment (words c p.ℓ .counter 0) j)
  | written (eq : x = Tile.written (Tile.shared cta) c.batch)
  | full (eq : x = Tile.release 733 (Tile.shared cta 2368 8))
  | empty (eq : x = Tile.release 739 (Tile.shared cta 2376 8))

theorem slot (hx : x ∈ Tile.working c p f t b j) : Slot c p t.2.1.val j x := by
  simp only [Tile.working,Tile.visits,Tile.responses,Tile.send,Tile.back,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|((h|h|h|h)|h) <;> try first
    | exact .quiet (quiet_opening h)
    | exact .quiet (quiet_initial h)
    | exact .quiet (quiet_choices h)
    | exact .quiet (quiet_finish h)
  · split at h <;> simp at h
    exact .increment h
  rcases h with rfl|rfl|h|rfl|rfl|rfl|rfl|rfl
  · exact .quiet Quiet.observe
  · exact .quiet Quiet.exchange
  · split at h <;> simp at h
    exact h.elim Slot.written Slot.full
  · exact .quiet Quiet.observe
  · exact .quiet Quiet.read
  · exact .empty rfl
  · exact .quiet Quiet.observe
  · exact .quiet Quiet.leave

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.slot
