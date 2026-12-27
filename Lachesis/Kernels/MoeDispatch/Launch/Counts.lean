import Kernels.MoeDispatch.Launch.Records
import Kernels.MoeDispatch.Exchange.Bank

/-! # The sanitize and stage tests use the same received count

An event on the far side of either test brings both the phase read and
the count read into the history. After substituting their replies the
signed comparison is the ordinary ticket test.
-/

namespace Lachesis.Dispatch
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}

/-- Counts at destination r indexed by sender. -/
structure CountReads (H : History S C) (j r : Nat) (n : Nat → Nat) : Prop where
  bound : ∀ q < 8, n q ≤ C.slots j
  read : ∀ {t : S.Thread} {e i k q v},
    (t.1.val = launch j 2 r ∨ t.1.val = launch j 4 r) → q < 8 →
    H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val r (At.received (C.before+j) q) 4,.read .weak .ret v⟩) →
    v = .num (n q)

namespace CountReads
variable {t : S.Thread} {P : H.Prefix t (fun _ => True)}
    {j r x i k u : Nat} {n : Nat → Nat} {e : H.E} {y : Ev Location}
    (counts : CountReads H j r n)
include counts

private theorem used {a : Nat} {v : VectorRead} (hj : j < C.count)
    (idx : t.1.val = launch j 2 r ∨ t.1.val = launch j 4 r)
    (pa : P.Aligned) (live : x < 8*C.slots j)
    (later : H.X.ev e = .own t (t,i) k y) (lt : a < i)
    (record : P.recd a = readVec (heapVec t.1.val r
      (At.received ((C.before+j)%2) (x/C.slots j)) 4 1) .weak v.told) :
    Sanitize.used x (C.slots j) v ↔ x%C.slots j < n (x/C.slots j) := by
  obtain ⟨lo,hi,_⟩ := H.contract.valid.step j hj
  have bound := H.contract.valid.room
  have sender : x/C.slots j < 8 := (Nat.div_lt_iff_lt_mul (by omega)).mpr live
  have small : n (x/C.slots j) < 2^31 := by have := counts.bound _ sender; omega
  obtain ⟨f,ev,_⟩ := Exchange.previous pa later lt (k := 0)
    (x := .acc ⟨heapBytes t.1.val r (At.received ((C.before+j)%2) (x/C.slots j)) 4,
      .read .weak .ret (v.told.own 0)⟩) (by rw [record]; rfl)
  have same : At.received ((C.before+j)%2) (x/C.slots j) =
      At.received (C.before+j) (x/C.slots j) := by simp [At.received]
  rw [same] at ev
  have answer := counts.read idx sender ev
  have mod := Nat.mod_lt x (show 0 < C.slots j by omega)
  rw [Sanitize.used,AllReduce.VectorRead.get,AllReduce.reply,answer,Val.loaded,
    Nat.mod_eq_of_lt (show n (x/C.slots j) < 2^(8*4) by omega),
    positive32 small,positive32 (by omega),Int.ofNat_lt]

theorem sanitize (K : Exchange.Clock H) (hr : r < 8) (idx : t.1.val = launch j 2 r)
    (pa : P.Aligned) (p : Sanitize.Plan P r (C.slots j) x) (live : x < 8*C.slots j)
    (later : H.X.ev e = .own t (t,i) k y) (lt : entry t.1.val+30 < i) :
    Sanitize.used x (C.slots j) p.count ↔ x%C.slots j < n (x/C.slots j) := by
  have hj : j < C.count := by have := H.contract.bound t.1; unfold launch at idx; omega
  apply counts.used hj (.inl idx) pa live later lt
  rw [← Exchange.sanitize_bank K hr idx live pa p later (by omega)]
  exact p.count_read live

theorem stage (K : Exchange.Clock H) (hr : r < 8) (idx : t.1.val = launch j 4 r)
    (pa : P.Aligned) (p : Stage.Plan P r (C.slots j) x u false) (live : x < 8*C.slots j)
    (later : H.X.ev e = .own t (t,i) k y) (lt : Stage.after (entry t.1.val) x u+10 < i) :
    Stage.used x (C.slots j) p.count ↔ x%C.slots j < n (x/C.slots j) := by
  have hj : j < C.count := by have := H.contract.bound t.1; unfold launch at idx; omega
  apply counts.used hj (.inr idx) pa live later lt
  have early : entry t.1.val+15 < i := by unfold Stage.after at lt; split at lt <;> omega
  rw [← Exchange.staged_bank K hr idx pa p later early]
  exact p.count_read rfl

end CountReads
end Lachesis.Dispatch
