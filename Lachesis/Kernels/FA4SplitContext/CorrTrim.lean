import Kernels.FA4SplitContext.PreparePlan

/-! # Dropping temporaries of the unrolled groups
The epilogue allocates monotonically increasing temporary register
numbers. A group can discharge the whole live bank by checking just
its low-water mark and the number of results above it. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {pc m n : Nat} {b keep : Regs}
  {tail : List (Entry L)} {cut : Nat}

def Below (cut : Nat) (b : Regs) : Prop := ∀ d v, b.lookup d = some v → d < cut

theorem below {ks : Regs} (low : Below cut b)
    (ok : ks.all (fun p => Nat.blt p.1 cut)) : Below cut (ks ++ b) := by
  induction ks with
  | nil => exact low
  | cons r rs ih =>
    intro d v h
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.cons_append,List.lookup_cons] at h
    split at h
    next eq => simpa [beq_iff_eq.mp eq] using Nat.blt_eq.mp ok.1
    exact ih ok.2 _ _ h

theorem kept {s : State} (k : Nat) (low : Below cut keep)
    (hi : (b.take k).all (fun p => Nat.ble cut p.1)) (drop : b.drop k = keep)
    (hs : Knows s b) : Knows s keep := by
  intro d v h
  have a := low d v h
  apply hs
  have eq := List.take_append_drop k b
  rw [drop] at eq
  rw [← eq]
  generalize b.take k = ks at hi ⊢
  clear eq
  induction ks with
  | nil => exact h
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hi
    have : r.1 ≠ d := by have := Nat.ble_eq.mp hi.1; omega
    rw [List.cons_append,List.lookup_cons,show (d == r.1) = false by simp [Ne.symm this]]
    exact ih hi.2

theorem trim (k : Nat) (low : Below cut keep)
    (hi : (b.take k).all (fun p => Nat.ble cut p.1)) (drop : b.drop k = keep)
    (next : Walk e n pc m keep tail) : Walk e n pc m b tail := by
  intro s hs
  exact next s ⟨hs.pc,hs.mt,kept k low hi drop hs.kn,trivial⟩

theorem trimMany (k : Nat) (low : Below cut keep)
    (hi : (b.take k).all (fun p => Nat.ble cut p.1)) (drop : b.drop k = keep)
    {saved : Regs} (live : Keeps b saved)
    (next : Walk e n pc m (saved ++ keep) tail) : Walk e n pc m b tail := by
  intro s hs
  have known := kept k low hi drop hs.kn
  refine next s ⟨hs.pc,hs.mt,?_,trivial⟩
  clear next
  intro x a h
  induction saved with
  | nil => exact known h
  | cons r rs ih =>
    rw [List.cons_append,List.lookup_cons] at h
    split at h
    next eq => cases beq_iff_eq.mp eq; cases h; exact hs.kn live.1
    exact ih live.2 h

theorem trimOne (k : Nat) (low : Below cut keep)
    (hi : (b.take k).all (fun p => Nat.ble cut p.1)) (drop : b.drop k = keep)
    {d v : Nat} (saved : b.lookup d = some v)
    (next : Walk e n pc m ((d,v)::keep) tail) : Walk e n pc m b tail := by
  intro s hs
  have loc : s.regs d = some v := hs.kn saved
  have known := kept k low hi drop hs.kn
  refine next s ⟨hs.pc,hs.mt,?_,trivial⟩
  intro x a h
  rw [List.lookup_cons] at h
  split at h
  next eq => cases beq_iff_eq.mp eq; cases h; exact loc
  exact known h

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.trim
