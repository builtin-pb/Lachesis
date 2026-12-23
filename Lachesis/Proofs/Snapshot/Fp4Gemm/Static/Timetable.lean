import Proofs.Snapshot.Fp4Gemm.Static.Tape
import Proofs.Snapshot.Shared.Project.Cursor

/-! # A timetable rules out a stall

A program whose threads each have a tape could run them one place after another, by a timetable. Give each stage of each place
a time, no earlier than those the thread passes before it. If every stopped wait lacks something that a thread, stopped at that
stage or before it, owes at an earlier time, then the stopped wait of least time lacks nothing: there is no stall. -/
namespace Lachesis.Project.Stall
open Flow Static

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta] [Inhabited Clu]
  [Inhabited L] {P : Prog Th Cta Clu L Nat} (c : Stall P) {t : Th} {i j k m : Nat}

/-- Thread `t` waits at stage `k` of record `i`. -/
def At (t : Th) (i k : Nat) : Prop := ∃ b j, c.X.WaitsAt c.D b ∧ c.name b = .own t i k j

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Clu] [Inhabited L] in
theorem At.waiting {c : Stall P} (h : c.At t i k) : c.Waiting t i := h.elim fun b h => h.elim fun j h => ⟨b,k,j,h⟩

/-- A thread stopped at a stage has done the events of the stages before. -/
theorem At.done {c : Stall P} {n l : Nat} {v : Ev L} (h : c.At t i k) (lt : j < i ∨ j = i ∧ n < k) (old : ownAt c.runs t j n l = some v) :
    ∃ e, c.label e = .own t j n l := by
  obtain ⟨b,_,pause,pos⟩ := h
  obtain ⟨e,he,_⟩ := c.prior pause pos lt old
  exact ⟨e,he⟩

/-- A thread waits at one stage of a record. -/
theorem At.one {c : Stall P} {k' : Nat} (h : c.At t i k) (h' : c.At t i k') : k = k' := by
  obtain ⟨b,j,pause,pos⟩ := h
  obtain ⟨b',j',pause',pos'⟩ := h'
  obtain ⟨_,_,ev⟩ := c.current pause pos
  obtain ⟨_,_,ev'⟩ := c.current pause' pos'
  rcases Nat.lt_trichotomy k k' with lt | eq | gt
  · exact (pause.1 (pause'.2.2 b (c.index.part.events.order ev ev' (.inr ⟨rfl,lt⟩)))).elim
  · exact eq
  · exact (pause'.1 (pause.2.2 b' (c.index.part.events.order ev' ev (.inr ⟨rfl,gt⟩)))).elim

variable (τ : Th → List Slot)

/-- Thread `t` is stopped at stage `k` of place `p`, or before. -/
def Behind (t : Th) (p : Spot) (k : Nat) : Prop :=
  ∃ i s, ∃ a : Slot, c.At t i s ∧ (τ t)[i]? = some a ∧ (a.spot < p ∨ a.spot = p ∧ s ≤ k)

/-- **No stall under a timetable.** -/
theorem timetable {α : Type} [Preorder α] [WellFoundedLT α] (time : Th → Spot → Nat → α)
    (up : ∀ t, ∀ a ∈ τ t, ∀ b ∈ τ t, ∀ k k', a.spot < b.spot ∨ a.spot = b.spot ∧ k ≤ k' → time t a.spot k ≤ time t b.spot k')
    (placed : ∀ t i k, c.At t i k → ∃ a, (τ t)[i]? = some a)
    (owes : ∀ t i k, ∀ a : Slot, c.At t i k → (τ t)[i]? = some a →
      ∃ t', ∃ b ∈ τ t', ∃ k', c.Behind τ t' b.spot k' ∧ time t' b.spot k' < time t a.spot k) : False := by
  have none : ∀ x : α, ∀ t i k, ∀ a : Slot, c.At t i k → (τ t)[i]? = some a → time t a.spot k = x → False := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      rintro t i k a wait slot rfl
      obtain ⟨t',b,hb,k',⟨i',s,a',wait',slot',le⟩,lt⟩ := owes t i k a wait slot
      exact ih _ ((up t' a' (List.mem_of_getElem? slot') b hb s k' le).trans_lt lt) t' i' s a' wait' slot' rfl
  obtain ⟨t,i,b,k,j,pause,pos⟩ := c.exists_wait
  obtain ⟨a,ha⟩ := placed t i k ⟨b,j,pause,pos⟩
  exact none _ t i k a ⟨b,j,pause,pos⟩ ha rfl

end Lachesis.Project.Stall
