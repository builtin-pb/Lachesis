import Kernels.FA4SplitContext.InputUnitOrigin
import Proofs.Kit.ByLocation

/-! # Operations on parameters and global data in the forward pass
The counter's atomic update has scope. Only a writer can have scope, and a
number suffices for every operation that reads, including that update. -/
namespace Lachesis.FA4SplitContext.Verification.Payload
open Front Flow Exec
open Dispatch (Location Record)
variable {R R' : Type} {p : Perf} {x : Op R p} {I : Ids} {E : Type}
  {G : Exec I E} {e : E} {a : Σ p, Op E p}

def Clean (x : Op R p) : Prop :=
  x.obj=false ∧ (x.writes=false → x.scope?=none) ∧
    ((∀ v, x.rv?=some v → ∃ n, v=.num n) → x.defined)

theorem map (f : R → R') : Clean (x.mapR f) ↔ Clean x := by
  cases x with
  | read s u _ => cases s <;> cases u <;> rfl
  | write s _ => cases s <;> rfl
  | rmw s _ _ _ => cases s <;> rfl
  | _ => rfl

theorem load {v} : Clean (Op.read (R:=R) .weak .ret v) := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro h
  obtain ⟨n,rfl⟩ := h v rfl
  rfl

theorem feed {v d} : Clean (Op.read (R:=R) .weak (.feed d) v) := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro h
  obtain ⟨n,rfl⟩ := h v rfl
  rfl

theorem atom {s o vs k v b} : Clean (Op.rmw (R:=R) (p:=p) s (.atom o vs k) b v) := by
  refine ⟨rfl,(by intro bad; cases bad),?_⟩
  intro h
  obtain ⟨n,rfl⟩ := h v rfl
  rfl

theorem store {s n} : Clean (Op.write (R:=R) (p:=p) s n) :=
  ⟨rfl,(by intro bad; cases bad),fun _ => rfl⟩

theorem ready (he : a ∈ G.acc? e) (ok : Clean a.2) :
    G.obj e=false ∧ (¬G.Writes e → ¬G.strong e) ∧
      ((G.Reads e → ∃ n, G.rv e=.num n) → a.2.defined) := by
  have ev := Option.mem_def.mp he
  refine ⟨by rw [obj,ev];exact ok.1,?_,?_⟩
  · intro nw
    have blank : a.2.writes=false := by
      cases h : a.2.writes
      · rfl
      exfalso
      apply nw
      unfold Writes
      split
      · trivial
      rw [ev]
      exact h
    have weak := ok.2.1 blank
    unfold strong scope?
    rcases acc_cases he with ⟨_,_,_,_,_,k,_⟩|⟨_,_,k,_⟩ <;> simp [k,ev,weak]
  intro num
  apply ok.2.2
  intro v read
  have got : a.2.rv?.isSome := Option.isSome_iff_exists.mpr ⟨v,read⟩
  obtain ⟨n,hn⟩ := num (by rw [Exec.Reads,ev]; exact got)
  exact ⟨n,by simpa only [rv,ev,Option.bind_some,read,Option.getD_some] using hn⟩

def Watch (S : Launches) (l : Location) : Prop :=
  let b := (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte l
  S.prog.space b=.global ∨ S.prog.space b=.param

def Good (S : Launches) (r : Record) : Prop :=
  (∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, Watch S l → Clean b.op) ∧
    ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Watch S l → Clean b.op

end Lachesis.FA4SplitContext.Verification.Payload
#print axioms Lachesis.FA4SplitContext.Verification.Payload.ready
