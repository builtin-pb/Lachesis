import Proofs.Snapshot.Shared.Slice.Table

/-!
# Register pieces of an unpacked word

Use the same register update as the full instruction evaluator.
Share a single check for every live piece and retain the existing
frame rule on the other destinations.
-/
namespace Lachesis.Slice
open Flow Project

def Table.unpack (b : Table) (p : Nat) : Line → Option Bank
  | (none,.unpack w ds a) => do
    guard (b.available p a)
    return parts id ∅ w (some (b.src a)) ds
  | _ => none

variable {L : Type} {b : Table} {e : Env Nat L} {s z : State} {cap ρ : Valuation}
  {g : Guard Nat} {i : Instr Nat} {r : StepOut L} {u : Bank}

private theorem same_pc {w n : Nat} (ds : List (Nat × Nat)) :
    (ds.foldl (fun q (d,j) => q.set d (bits n (j*w) w)) s).pc = s.pc := by
  induction ds generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih (s:=s.set a.1 (bits n (a.2*w) w))

theorem Table.unpack_ok (h : Holds b s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (site : e.code[s.pc]? = some (g,i)) (ok : b.unpack s.pc (g,i) = some u)
    (fault : i.mask = none → s.fault = false)
    (next : Issued e s r z) : z.pc = s.pc+1 ∧ Flow.Holds ρ u z := by
  cases g <;> cases i <;> try contradiction
  rename_i w ds a
  simp only [unpack,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨⟩,go,rfl⟩ := ok
  have read := h.read fix cfg ((Option.guard_eq_some' _).mp go)
  let n := (b.src a).eval ρ
  let after := ds.zipIdx.foldl (fun q (d,j) => q.set d (bits n (j*w) w)) s
  have ready : Ready e s := Can.valid site rfl (fault rfl) ⟨(),⟨[],[]⟩,after.adv,
    by simp [Instr.step,read,after,n]⟩
  obtain ⟨⟨⟩,step⟩ := took site rfl (fault rfl) (ready.valid next)
  simp only [Instr.step,read,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨rfl,rfl⟩ := step
  have empty : Flow.Holds ρ (∅ : Bank) s := by simp [Flow.Holds]
  exact ⟨congrArg Nat.succ (same_pc ds.zipIdx), (empty.parts (reduce:=id) (fun _ => rfl)
    (v:=some (b.src a)) (n:=n) (fits_term.mpr rfl) ds w).adv⟩

end Lachesis.Slice
