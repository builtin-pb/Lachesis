import Kernels.FA4SplitContext.CorrLowCheck
import Kernels.FA4SplitContext.CorrWriterSite

/-! # Only the loader can supply query data and the two Q words -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Tile Output
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {pc addr : Nat}

def loader (pc : Nat) := Nat.ble 744 pc && Nat.blt pc 1360
def middle (addr : Nat) := Nat.ble 1040 addr && Nat.ble (addr+8) 3456
def safe (addr : Nat) := Nat.ble 1040 addr && Nat.blt addr 3456

noncomputable def examine (pc : Nat) (op : Instr Reg) : Bool :=
  loader pc || match op with
  | .arrive _ (.sp .shared) _ d .. | .commit d none | .alloc d _ => separated middle pc d
  | .cpBulk .. => false
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9500000 in
theorem tested : (List.range 5309).all (fun pc => examine pc (lineAt pc).2) = true := by
  decide +kernel

structure Silent (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.op.reads → b.op.writes →
    ∀ x o, o<16 → atByte x o ∉ b.fp
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes →
    ∀ x o, (o<16 ∨ 2432≤o) → atByte x o ∉ b.fp

theorem Silent.only (h : Only safe r) : Silent r := by
  constructor
  · intro st hs b hb _ _ x o low hit
    refine h.own st hs b hb _ hit x o ?_ rfl
    apply Bool.eq_false_iff.mpr
    intro bad
    simp only [safe,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at bad
    omega
  intro us hu b hb _ x o gap hit
  refine h.unit us hu b hb _ hit x o ?_ rfl
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [safe,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at bad
  omega

theorem Silent.failed (h : Silent r) : Silent r.fail := by
  refine ⟨?_,h.unit⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with good|bad
  · exact h.own _ good _ hb
  obtain rfl := List.mem_singleton.mp bad
  simp at hb

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem away {fp : List Location} {w : Win} (win : w = .sp .shared ∨ w = .cluster)
    (ref : (S.prog.env t).mbar w addr = some fp)
    (keep : middle addr)
    (x o : Nat) (gap : o<16 ∨ 2432≤o) : atByte x o ∉ fp := by
  intro hit
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp ref
  obtain ⟨i,hi,h⟩ := mapM_mem mem _ hit
  obtain ⟨j,eq,place⟩ := window H ht win h
  have le := List.mem_range.mp hi
  simp [atByte] at place
  simp only [middle,Bool.and_eq_true,Nat.ble_eq] at keep
  omega

end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.tested
