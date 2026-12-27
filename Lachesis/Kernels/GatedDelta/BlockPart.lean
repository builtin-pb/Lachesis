import Kernels.GatedDelta.BlockCut

/-! # A piece between two cuts whose masks hold every register that counts

`M` holds all that is written at the first cut and of use later, `M'` at
the second. A piece names only the numbers it needs of the first. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc pc' M M' keep : Nat} {F : Nat → Nat} {q : Tree}
  {fin fin' : Regs} {as : List Code}

noncomputable def part (w l pc pc' : Nat) (fin fin' : Regs) (M M' keep : Nat) (as : List Code) : Bool :=
  Nat.beq (bits1 (keys fin) M) M && Nat.beq (bits1 (keys fin') M') M' && piece w l pc pc' fin fin' M M' keep as

theorem part_plain {w l : Nat} :
    part w l pc pc' fin fin' M M' keep (as.map Code.plain) = part w l pc pc' fin fin' M M' keep as := by
  rw [part, part, piece_plain]

theorem Walk.part (h : Setup k d) {K : (Nat → Nat) → Tree}
    (hc : part (wp t) (ln t) pc pc' fin fin' M M' keep as = true) (hF : Holds F fin)
    (cont : ∀ F', Holds F' fin' → (∀ r, keep.testBit r = true → F' r = F r) →
      Walk (env k d t) n pc' (m + meets as) (bank M' F') (K F')) :
    Walk (env k d t) (n + cost as) pc m (bank M F) (Tree.acts (env k d t) t as F K) := by
  unfold GatedDelta.part at hc
  simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨e, e'⟩, hc⟩ := hc
  have := Walk.piece h hc hF (n := n) (m := m) (K := K) (by rw [e']; exact cont)
  rwa [e] at this

/-- A register set by hand, from a file to a file. -/
theorem bank_cons {r v : Nat} (cont : Walk (env k d t) n pc m (bank (M ||| 2^r) (over F [(r,v)])) q) :
    Walk (env k d t) n pc m ((r,v)::bank M F) q := by
  refine Walk.forget cont fun x y hx => ?_
  rw [bank_lookup] at hx
  split at hx
  · next hr =>
    rw [List.lookup_cons]
    by_cases e : x = r
    · subst e; simpa [over] using hx
    · rw [beq_eq_false_iff_ne.2 e, bank_lookup]
      have : M.testBit x = true := (bit_or.1 hr).resolve_right e
      rw [ite_eq_left this]
      simpa [over, List.lookup_cons, beq_eq_false_iff_ne.2 e] using hx
  · cases hx

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.part
#print axioms Lachesis.GatedDelta.bank_cons
