import Kernels.GatedDelta.WordsAll
import Kernels.GatedDelta.Truth
import Kernels.GatedDelta.HostOwners

/-! # Who uses a byte of the host

Each access of a run to the host's memory is to an input, to the
thread's own row of a state, to a map of its block or to a tile of the
output. These are apart. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

/-- A byte of an array of the launch. -/
def Belongs (k : KLaunch) (x : Arr) (l : Loc) : Prop := ∃ j < x.size k, k.allocLoc 1 (x.addr k + j) = some l

/-- A mutable array shares no byte with another. -/
theorem Setup.same_array (s : Setup k d) {x y : Arr} {l : Loc} (hx : Belongs k x l) (hy : Belongs k y l) (m : x ∈ [Arr.out, .pool, .work]) : x = y := by
  by_contra ne
  obtain ⟨i, hi, h1⟩ := hx
  obtain ⟨j, hj, h2⟩ := hy
  have := KLaunch.allocLoc_inj h1 h2
  rcases s.host.apart x m y ne with h | h <;> omega

/-- The slot is one of the pool. -/
theorem Setup.row_slot (s : Setup k d) {t : Thread k} {i slot : Nat} {p : Prop} (hi : i < tasks k t.1)
    (hs : slot = readSlot k (seqNo k t.1 i) ∧ readSlot k (seqNo k t.1 i) ≠ 0xffffffff ∨ p ∧ slot = writeSlot k (seqNo k t.1 i)) : slot = writeSlot k (seqNo k t.1 i) :=
  hs.elim (fun h => h.1.trans ((s.host.indices _ (s.seq_lt t.1.isLt hi)).2.2.resolve_left h.2)) (·.2)

namespace Host
variable {t : Thread k} {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} {l : Loc}

/-- The array of the access. -/
theorem array (s : Setup k d) (h : Host t op fp) (hl : l ∈ fp) : ∃ x, Belongs k x l ∧ (x ∈ [Arr.out, .pool, .work] ∨ op.writes = false) := by
  cases h with
  | @input x h hx hf => exact ⟨x, hf l hl, .inr h⟩
  | state _ hw hi hq hs hf =>
    rw [hf, s.row_slot hi hs] at hl
    exact ⟨.pool, s.pool_byte (s.seq_lt t.1.isLt hi) (head_lt ..) (by have := t.2.isLt; have := s.nthreads; unfold wp at hw; omega) hq hl, .inl (by decide)⟩
  | @edit q _ _ hf => exact ⟨.work, s.work_byte t.1.isLt q.isLt (hf l hl), .inl (by decide)⟩
  | @box q _ _ hf => exact ⟨.work, s.work_byte t.1.isLt q.isLt (hf ▸ hl), .inl (by decide)⟩
  | tile _ _ hi hu hf _ => rw [hf] at hl; exact ⟨.out, s.tile_within (j := 3) (s.start_le (s.seq_lt t.1.isLt hi)) (head_lt ..) hu hl, .inl (by decide)⟩

end Host

end Lachesis.GatedDelta
