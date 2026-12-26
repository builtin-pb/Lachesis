import Kernels.MegaMoe.Loop

/-! # A block's number that every way in sets to one of a few constants -/

namespace Lachesis.MegaMoe
open Front Flow Warp

def constOk (v H : Nat) (L : List Nat) : Bool := (match headOfVar v with | some q => Nat.beq q H | none => false) && (cutOf H).isSome && Nat.blt 0 H && Nat.blt H len && Nat.ble 100000 v && (predT H).all fun p => (edge p H).any fun (w, u) => Nat.beq w v && match u with
  | some u => (match strip u with | .lit x => L.any (Nat.beq x) | _ => false)
  | none => false

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

theorem Way.consts (T : Way e rs z st ρ) {v H : Nat} {L : List Nat} (ok : constOk v H L = true) : ∀ {i}, i ≤ rs.length → (0 < cnt st H i ∨ (st i).pc = H) → ρ i v ∈ L := by
  unfold constOk at ok
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1, hcut⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have h1 : headOfVar v = some H := by
    split at h1
    · rename_i q hq; rw [Nat.beq_eq] at h1; rw [hq, h1]
    · cases h1
  intro i
  induction i with
  | zero => intro _ h; rcases h with h | h; · cases h
            · have := T.pc0; omega
  | succ i ih =>
    intro hi h
    by_cases hH : (st (i + 1)).pc = H
    · have h7 : (st i).pc ∈ predT H := by
        have := (T.came (i := i) (by omega) (by omega)).2
        rw [hH] at this
        obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hcut
        rw [hB] at this; exact this
      obtain ⟨⟨w, u⟩, h8, h9⟩ := List.any_eq_true.1 (List.all_eq_true.1 h5 _ h7)
      rw [Bool.and_eq_true, Nat.beq_eq] at h9
      obtain ⟨rfl, h9⟩ := h9
      cases u with
      | none => cases h9
      | some u =>
        simp only at h9
        rw [T.enters' (i := i) (by omega) rfl hH rfl h8, ← strip_eval]
        split at h9
        · rename_i x hx
          obtain ⟨y, h10, h11⟩ := List.any_eq_true.1 h9
          rw [hx, Nat.beq_eq] at *; subst h11; exact h10
        · cases h9
    · have h6 : 0 < cnt st H i ∨ (st i).pc = H := by
        rcases h with h | h
        · simp only [cnt] at h; by_cases h7 : (st i).pc = H
          · exact .inr h7
          · rw [ite_eq_right h7] at h; exact .inl (by omega)
        · exact absurd h hH
      rw [T.keep (by omega) (by have := T.pc_lt (i := i) (by omega); unfold ans; unfold len at this; omega) ?_]
      · exact ih (by omega) h6
      · by_contra h7
        have h7 : ownBy (st (i + 1)).pc v = true := by simpa using h7
        rcases T.goes (i := i) (by omega) with h8 | ⟨h8, -⟩
        · unfold ownBy at h7; rw [h8, show cutOf len = none by decide +kernel] at h7; cases h7
        · have := own_head h7 ((T.nx (by omega : i < rs.length)).on.1.next h8).2.1
          rw [h1] at this; exact hH (Option.some.inj this).symm

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.Way.consts
