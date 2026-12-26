import Proofs.Exist.Serial

/-!
# A stop within one record

A lane stops at a stage that holds one blocking access, whose condition fails on what the final memory returns.
-/

namespace Lachesis.Exist

variable {L : Type}

/-- Stage `k` of the record waits on `M`. The value in the record is left free, since the access has not returned. -/
def Stalled (d : L → Space) (M : Mem L) (r : StepOut L) (k : Nat) : Prop :=
  ∃ (a : Access L Empty .thread) (v : Val), r.own[k]? = some [.acc a] ∧ a.op.blocks ∧ a.fp ≠ [] ∧
    Mem.Read d M a.fp v ∧ (a.op.withVal v).answers = false

variable {d : L → Space} {M : Mem L} {ys xs : List (List (Ev L))} {r : StepOut L} {k : Nat}

theorem Stalled.lt (h : Stalled d M r k) : k < r.own.length := by
  obtain ⟨_,_,h,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp h).1

theorem Stalled.prefix (h : Stalled d M ⟨ys,[]⟩ k) (cut : r.own = xs ++ ys) : Stalled d M r (xs.length + k) := by
  obtain ⟨a,v,h,rest⟩ := h
  exact ⟨a,v,by rw [cut,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact h,rest⟩

theorem Stalled.append (h : Stalled d M ⟨ys,[]⟩ k) (zs : List (List (Ev L))) : Stalled d M ⟨ys ++ zs,[]⟩ k := by
  have lt := h.lt
  obtain ⟨a,v,h,rest⟩ := h
  exact ⟨a,v,(List.getElem?_append_left lt).trans h,rest⟩

end Lachesis.Exist
