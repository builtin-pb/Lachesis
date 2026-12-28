import Kernels.FA4Backward.Main.Avoid
import Kernels.FA4Backward.Main.Signal
import Kernels.FA4Backward.Main.Span

/-! # Ruling out handle traffic at ordinary shared and warp operations

Exclude the entire area touched by the operation, independently of the
answer to a poll, arrival or warp offer. A mismatch can shorten a record
but cannot turn these accesses into handle or CTA barrier 5 traffic. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {m pc x c p n tx : Nat} {sc : Scope} {wr : Wr} {odd : Bool}

theorem shared_outside (sep : p+n ≤ 288 ∨ 292 ≤ p) :
    ∀ l ∈ sharedBytes c p n, ¬Protected l := by
  rintro l hl ⟨d,hd|hd|hd⟩
  · obtain ⟨_,lo,hi⟩ := sharedBytes_overlap hl hd
    omega
  · obtain ⟨i,_,rfl⟩ := mem_sharedBytes.mp hl
    simp [FA4Causal.sm_eq,Alloc.hand] at hd
  · obtain ⟨i,_,rfl⟩ := mem_sharedBytes.mp hl
    simp [FA4Causal.sm_eq,gate] at hd

theorem poll_outside {rd : Rd} (sep : p+8 ≤ 288 ∨ 292 ≤ p) :
    Outside t (.poll (sharedBytes c p 8) sc odd rd) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  simpa [Avoid,pollRecord,Ev.fp] using (shared_outside (c:=c) sep)

theorem signal_outside (sep : p+8 ≤ 288 ∨ 292 ≤ p) :
    Outside t (.signal (sharedBytes c p 8) sc wr tx) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  simpa [Avoid,signalRecord,Ev.fp] using (shared_outside (c:=c) sep)

theorem meet_outside (t : S.Thread) (m : Nat) :
    ¬Protected ((S.prog.env t).meet full m) := by
  rw [shuffle_slot]
  rintro ⟨d,hd|hd|hd⟩
  · obtain ⟨i,_,eq⟩ := mem_sharedBytes.mp hd
    simp [FA4Causal.sm_eq] at eq
  · simp [Alloc.hand] at hd
  · simp [gate] at hd

private theorem meet_place (t : S.Thread) (m : Nat) :
    ∀ a b, (a,b) = (S.prog.env t).meet full m → ¬Protected (a,b) := by
  intro a b eq
  rw [eq]
  exact meet_outside t m

theorem sync_avoid {ord test : Bool} {u : Told}
    {rest : List (List (Ev Place))}
    (h : ∀ st ∈ rest, ∀ e ∈ st, ∀ l ∈ e.fp, ¬Protected l) :
    Avoid (sync t m pc x ord u rest test) := by
  unfold sync
  dsimp only
  split
  · refine ⟨?_,by simp⟩
    intro st hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [Ev.fp,meetEv] <;> exact meet_place t m
    exact h st hs
  · simp [Avoid,meetEv,Ev.fp]
    exact meet_place t m

theorem elect_outside : Outside t (elect t pc) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  exact sync_avoid (by simp)

theorem broadcast_outside : Outside t (.broadcast pc x) := by
  rintro m r ⟨u,rfl⟩
  unfold shuffleRecord
  dsimp only
  split
  · split <;> simp [Avoid,StepOut.fail,syncEvs,meetEv,Ev.fp] <;> exact meet_place t m
  · simp [Avoid,StepOut.fail,meetEv,Ev.fp]
    exact meet_place t m

variable {g f : List Act} {a : Act}

theorem append_outside (hl : ∀ a ∈ g, Outside t a) (hr : ∀ a ∈ f, Outside t a) :
    ∀ a ∈ g++f, Outside t a := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

theorem cons_outside (hl : Outside t a) (hr : ∀ b ∈ g, Outside t b) :
    ∀ b ∈ a::g, Outside t b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact hl
  exact hr b hb

theorem gate_outside {P : Prop} [Decidable P] (h : ∀ b ∈ g, Outside t b) :
    ∀ b ∈ Main.gate P g, Outside t b := by
  unfold Main.gate
  split
  · exact h
  simp

theorem picked_outside (h : ∀ a ∈ g, Outside t a) :
    ∀ a ∈ picked D t pc g, Outside t a :=
  cons_outside elect_outside (gate_outside h)

theorem one_outside (h : Outside t a) : ∀ b ∈ [a], Outside t b := by
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact h

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.sync_avoid
