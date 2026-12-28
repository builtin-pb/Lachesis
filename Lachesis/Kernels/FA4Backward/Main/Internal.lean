import Kernels.FA4Backward.Main.SitesAll

/-! # Footprints that cannot touch a host buffer

In the participating launch's namespace, before the heap locations
are mapped. Check both stages of a warp rendezvous, including a
mismatch, and rule out a reduction issue by its opcode. -/

namespace Lachesis.Backward.Main
open Front Setup Script

def internalLoc {S : Launches} (t : S.Thread) (l : Place) : Prop :=
  match l.2 with
  | .heap .. | .byte _ none _ | .byte _ (some (_,some _)) _ => False
  | .byte v (some (_,none)) _ => v = FA4Causal.smem
  | .alloc c n => c = block t - block t%2 ∧ n = 2
  | .hand c | .cround c _ => c = block t - block t%2
  | _ => True

def Internal {S : Launches} (t : S.Thread) (r : Record) : Prop :=
  (∀ st ∈ r.own, ∀ e ∈ st, e ≠ .issue .bulkGroup ∧ ∀ l ∈ e.fp, internalLoc t l) ∧
  (∀ st ∈ r.unit, ∀ b ∈ st, ∀ l ∈ b.fp, internalLoc t l)

namespace Internal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {pc m x p n c k : Nat} {w : Bool} {u : Told}

theorem shared : ∀ l ∈ sharedBytes c p n, internalLoc t l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
  simp [FA4Causal.sm_eq,internalLoc]

theorem meeting (t : S.Thread) (m : Nat) : internalLoc t ((S.prog.env t).meet full m) := by
  rw [shuffle_slot]; trivial

theorem meet_place (t : S.Thread) (m : Nat) :
    ∀ a b, (a,b) = (S.prog.env t).meet full m → internalLoc t (a,b) := by
  intro a b eq
  rw [eq]
  exact meeting t m

theorem synced {ord test : Bool} {rest : List (List (Ev Place))}
    (h : ∀ st ∈ rest, ∀ e ∈ st, e ≠ .issue .bulkGroup ∧ ∀ l ∈ e.fp, internalLoc t l) :
    Internal t (sync t m pc x ord u rest test) := by
  unfold sync
  dsimp only
  split
  · refine ⟨?_,by simp⟩
    intro st hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [Ev.fp,meetEv] <;> exact meet_place t m
    exact h st hs
  simp [Internal,meetEv,Ev.fp]
  exact meet_place t m

theorem shuffled {lane : Fin 32} : Internal t (shuffleRecord t m pc x lane u) := by
  unfold shuffleRecord
  dsimp only
  split
  · split <;> simp [Internal,StepOut.fail,syncEvs,meetEv,Ev.fp] <;> exact meet_place t m
  simp [Internal,StepOut.fail,meetEv,Ev.fp]
  exact meet_place t m

theorem counted_bar {bid : BarId} (h : shape t (.barrier t pc bid k w) m r) : Internal t r := by
  obtain ⟨⟨u,rfl⟩,_⟩ := h
  apply synced
  cases w <;> simp [counted,barEvs,Ev.fp,bar_slot,internalLoc]

theorem quiet (h : Quiet t r) : r.unit = [] := by
  rcases h with rfl | h
  · rfl
  exact h.1

theorem take (h : shape t (.alloc t) m r) : Internal t r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.grant
  dsimp only
  split_ifs <;> simp [Ev.fp,shuffle_slot,Alloc.word,Alloc.hand,internalLoc,
    Alloc.mem_cells,mem_sharedBytes,FA4Causal.sm_eq] <;>
    grind

theorem stop (h : shape t (.relinquish t) m r) : Internal t r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.giveUp
  dsimp only
  split_ifs <;> simp [Ev.fp,Alloc.word,internalLoc]

theorem give (h : shape t (.dealloc t) m r) : Internal t r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.free
  dsimp only
  split_ifs <;> simp [Ev.fp,Alloc.word,internalLoc,Alloc.mem_cells]

end Internal
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Internal.take
