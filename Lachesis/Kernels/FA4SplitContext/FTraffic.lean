import Kernels.FA4SplitContext.FMma
import Kernels.FA4SplitContext.W15Word

/-! # Forward event classification near the work mailbox

We distinguish samples and arrivals from unrelated accesses by their
actual byte footprints. Only the scheduler cohort can publish the four
payload words or arrive on the full word.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {x pc : Nat} {r : Record}

def Gets (i : Nat) : Prop := i ∈ [358,735,1303,2152,3308,5299]
def Opens (i : Nat) : Prop := i ∈ [359,736,1304,2153,3309,5300]
def Gives (i : Nat) : Prop := i ∈ [362,739,1306,2156,3312,5303]

inductive Traffic (t : S.Thread) (pc : Nat) : Nat → Access Location Empty .thread → Prop where
  | safe {k} {a : Access Location Empty .thread} : (∀ l ∈ a.fp, Away l) → Traffic t pc k a
  | init (empty : Bool) :
      Traffic t pc 0 ⟨shared t.2.1.val (W15.offset empty) 8,.fresh (W15.capacity empty)⟩
  | sample (empty : Bool) {k s q v} :
      (empty = false → Gets pc) →
      (Op.read (.strong s .cta) q v : Op Empty .thread).query →
      Traffic t pc k ⟨shared t.2.1.val (W15.offset empty) 8,.read (.strong s .cta) q v⟩
  | publish (empty : Bool) {v} :
      (empty = false → t.2.2.val/32 = 15) → (empty = true → Gives pc) →
      Traffic t pc 0 ⟨shared t.2.1.val (W15.offset empty) 8,
        .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩
  | payload {k o} {op : Op Empty .thread} : 2384 ≤ o → o+4 ≤ 2400 → o%4 = 0 →
      (op.writes → t.2.2.val/32 = 15 ∧ ∃ v, op = .write .weak v) →
      (op.reads → Opens pc ∧ ∃ v, op = .read .weak .ret v) →
      Traffic t pc k ⟨shared t.2.1.val o 4,op⟩

structure Verified (t : S.Thread) (pc : Nat) (r : Record) : Prop where
  own : ∀ {k st}, r.own[k]? = some st → ∀ b, Ev.acc b ∈ st → Traffic t pc k b
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, (b.op.writes → ∀ l ∈ b.fp, Away l) ∧ ¬CoversWord b.fp

theorem Apart.ok (h : Apart r) : Verified t pc r :=
  ⟨fun {_ _} g a ha => .safe (h.own _ (List.mem_of_getElem? g) _ ha),h.unit⟩

theorem Far.ok (h : Far r) : Verified t pc r :=
  Apart.ok ⟨h.own, fun us hu b hb =>
    ⟨fun _ => h.unit _ hu _ hb,noWord (h.unit _ hu _ hb)⟩⟩

theorem Verified.nil : Verified t pc ⟨[],[]⟩ := by
  constructor <;> simp

theorem Verified.fail (h : Verified t pc r) : Verified t pc r.fail := by
  refine ⟨?_,h.unit⟩
  intro k st at_ b hb
  by_cases lt : k < r.own.length
  · rw [StepOut.fail,List.getElem?_append_left lt] at at_
    exact h.own at_ b hb
  rw [StepOut.fail,List.getElem?_append_right (by omega)] at at_
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? at_)
  simp at hb

theorem Verified.single {b} (h : Traffic t pc 0 b) :
    Verified t pc ⟨[[.acc b]],[]⟩ := by
  constructor
  · intro k st at_ a ha
    have lt : k < 1 := (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : k = 0 := by omega
    cases at_
    cases List.mem_singleton.mp ha
    exact h
  simp

end Lachesis.FA4SplitContext.Tile
