import Kernels.MoeDispatch.Results
import Proofs.Kit.Loops

/-! # One exchange for dispatch and one for combine

Number them from zero, even on restart. The two words are reused separately.
Only the predecessor on the same word needs to carry a different tag.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

def grid (i r : Nat) := launch (i/2) (1+4*(i%2)) r

def offset (c i s : Nat) :=
  if i%2 = 0 then At.dispatch s else At.combine c s

def tag (before i : Nat) := (2*before+i+1) % 2^32

@[simp] theorem dispatch (j r : Nat) : grid (2*j) r = launch j 1 r := by
  unfold grid launch
  omega

@[simp] theorem combine (j r : Nat) : grid (2*j+1) r = launch j 5 r := by
  unfold grid launch
  omega


@[simp] theorem dispatch_offset (c j s : Nat) : offset c (2*j) s = At.dispatch s := by
  rw [offset, ite_eq_left (by omega)]

@[simp] theorem combine_offset (c j s : Nat) : offset c (2*j+1) s = At.combine c s := by
  rw [offset, ite_eq_right (by omega)]

theorem same {c i j s : Nat} (eq : i%2 = j%2) : offset c i s = offset c j s := by
  simp only [offset, eq]

theorem tag_lt (n i : Nat) : tag n i < 2^32 := Nat.mod_lt _ (by decide)

theorem tag_next (n i : Nat) : tag n (i+2) ≠ tag n i := by
  unfold tag
  omega

theorem compare {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    (Cond.cmp .ne 32 true y true).eval (.num x) = some (decide (x = y)) := by
  rw [Cond.eval_cmp]
  have iff : toInt 32 x = toInt 32 y ↔ x = y := by
    unfold toInt
    split_ifs <;> omega
  by_cases eq : x = y
  · subst x
    simp [Cmp.on, Cmp.test]
  · have ne := mt iff.mp eq
    simp [Cmp.on, Cmp.test, ne, eq]

/-- If the spin returned a number, it equals the requested tag. The proof
uses only the blocking read, so the initial test can have any answer. -/
theorem answered {I : Ids} {E : Type} {G : Exec I E} (h : G.Admitted)
    {e : E} {t q k raw sem v} {x y : Nat}
    (he : G.ev e = .own t q k (.acc ⟨raw,.read sem (.wait (.cmp .ne 32 true y true)) v⟩))
    (hx : x < 2^32) (hy : y < 2^32) (rv : G.rv e = .num x) : x = y := by
  have yes := h.blocks_answers he rfl
  rw [Exec.rv, acc?, he] at rv
  change v = _ at rv
  change ((Cond.cmp .ne 32 true y true).eval v == some true) = true at yes
  simpa only [rv, compare hx hy, beq_iff_eq, Option.some.injEq, decide_eq_true_eq] using yes

end Lachesis.Dispatch.Exchange
