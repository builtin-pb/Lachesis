import Kernels.FA4SplitContext.FNumbers
import Kernels.FA4SplitContext.FAlloc

/-! # Shared control records cannot publish objects in the data arrays -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr : Nat}

def ctrls (n : Nat) := control n 1

structure Protected (r : Record) : Prop where
  own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.op.writes →
    (∀ l ∈ b.fp, Outside ctrls l) ∨ ∃ sem v, b.op = .write sem v
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes →
    (∀ l ∈ b.fp, Outside ctrls l) ∨ (∃ sem v, b.op = .write sem v) ∨
    ∃ j fp v, b.op = .copy j ∧ us[j]? = some ⟨fp,.read .weak (.feed .src) v⟩ ∧
      ∀ l ∈ fp, ∃ x off, l = (some 1,.heap x off)

theorem Only.protected (h : Only ctrls r) : Protected r :=
  ⟨fun s hs b hb _ => .inl (h.own s hs b hb),fun us hu b hb _ => .inl (h.unit us hu b hb)⟩

theorem Protected.fail (h : Protected r) : Protected r.fail := by
  refine ⟨?_,h.unit⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with hs|hs
  · exact h.own st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  simp at hb

theorem control_bytes {n : Nat} (h : control addr n) (b : Nat) (lo : addr ≤ b)
    (hi : b < addr+n) : ctrls b := by
  simp only [ctrls,control,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h ⊢
  omega

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem ctrl_bytes {fp : List Location} {al n : Nat} {w : Win}
    (win : w = .sp .shared ∨ w = .cluster) (loc : (S.prog.env t).bytes w al n addr = some fp)
    (out : control addr n) : ∀ l ∈ fp, Outside ctrls l := by
  intro l hl
  obtain ⟨_,_,mem⟩ := Option.bind_eq_some_iff.mp loc
  obtain ⟨i,hi,here⟩ := mapM_mem mem _ hl
  have lt := List.mem_range.mp hi
  obtain ⟨j,eq,rfl⟩ := window H ht win here
  intro x k h bad
  simp at bad
  have yes := control_bytes out (1024+k) (by omega) (by omega)
  rw [yes] at h
  contradiction

theorem protect_commit {d} (ha : s.val (S.prog.env t) d = some addr) (out : control addr 8)
    (step : Instr.step (S.prog.env t) s u v (.commit d none) = some (r,z)) : Protected r := by
  simp only [Instr.step,ha,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,us,hu,rfl,_⟩ := step
  refine ⟨?_,?_⟩
  · intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  intro bs hbs b hb _
  obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
  obtain rfl := List.mem_singleton.mp hd
  simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨fp,hf,rfl⟩ := read
  obtain rfl := List.mem_singleton.mp hb
  exact .inl (ctrl_bytes H ht (.inr rfl) hf out)

end Lachesis.FA4SplitContext.Tile
