import Proofs.Snapshot.Fp4Gemm.Static.Tape

/-! # Finding a slot of a tape

A slot with a property lies in one of the parts of two nested loops (`Nest.exists_tape`), and in a leg it is one of the leg's calls
(`Leg.made`). -/
namespace Lachesis.Static
open Flow Warp

theorem Nest.exists_tape {N : Nest} {P : Slot → Prop} : (∃ c ∈ N.tape, P c) ↔ (∃ c ∈ N.head, P c) ∨
    (∃ i < N.turns, (∃ c ∈ N.before i, P c) ∨ (∃ k < N.steps, ∃ c ∈ N.body i k, P c) ∨ ∃ c ∈ N.after i, P c) ∨ ∃ c ∈ N.tail, P c := by
  simp only [Nest.mem_tape,Nest.mem_turn]
  constructor
  · rintro ⟨c,h | ⟨i,hi,h | ⟨k,hk,h⟩ | h⟩ | h,p⟩
    exacts [.inl ⟨c,h,p⟩,.inr (.inl ⟨i,hi,.inl ⟨c,h,p⟩⟩),.inr (.inl ⟨i,hi,.inr (.inl ⟨k,hk,c,h,p⟩)⟩),
      .inr (.inl ⟨i,hi,.inr (.inr ⟨c,h,p⟩)⟩),.inr (.inr ⟨c,h,p⟩)]
  · rintro (⟨c,h,p⟩ | ⟨i,hi,⟨c,h,p⟩ | ⟨k,hk,c,h,p⟩ | ⟨c,h,p⟩⟩ | ⟨c,h,p⟩)
    exacts [⟨c,.inl h,p⟩,⟨c,.inr (.inl ⟨i,hi,.inl h⟩),p⟩,⟨c,.inr (.inl ⟨i,hi,.inr (.inl ⟨k,hk,h⟩)⟩),p⟩,
      ⟨c,.inr (.inl ⟨i,hi,.inr (.inr h)⟩),p⟩,⟨c,.inr (.inr h),p⟩]

/-- The lines of a leg's calls. -/
def Leg.calls (l : Leg) : List Nat := (l.log.filter (·.op.isSome)).map (·.pc)

/-- A leg's slots are its entries, each at its place. -/
theorem Leg.exists_slots {l : Leg} {place : Nat → Spot} {cfg : Config} {ρ : Valuation} {p : Spot} {o : Option (Instr Term)} :
    (∃ c ∈ l.slots place cfg ρ, c.spot = p ∧ c.op = o) ↔ ∃ a ∈ l.log, a.op = o ∧ p = place a.pc := by
  simp only [Leg.slots,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl,rfl⟩; exact ⟨a,ha,rfl,rfl⟩
  · rintro ⟨a,ha,rfl,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,rfl,rfl⟩

/-- **A call of a leg is at a line that the leg calls**, and there it is. -/
theorem Leg.made {l : Leg} {place : Nat → Spot} {cfg : Config} {ρ : Valuation} {p : Spot} (same : ∀ q, (place q).pc = q) :
    (∃ c ∈ l.slots place cfg ρ, c.op.isSome ∧ c.spot = p) ↔ p = place p.pc ∧ p.pc ∈ l.calls := by
  simp only [Leg.slots,Leg.calls,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,op,rfl⟩
    simp only [Entry.slot,same] at op ⊢
    exact ⟨trivial,a,⟨ha,op⟩,rfl⟩
  · rintro ⟨e,a,⟨ha,op⟩,pc⟩; exact ⟨_,⟨a,ha,rfl⟩,op,by rw [e,← pc]; rfl⟩

end Lachesis.Static
