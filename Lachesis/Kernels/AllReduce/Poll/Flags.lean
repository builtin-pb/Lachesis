import Kernels.AllReduce.Poll.State

/-! # The full-vector fast path -/

namespace Lachesis.AllReduce.Poll
open Front Flow

variable {A : Input} {j pc q p x y v : Nat} {b : Regs} {rs : Log}

theorem compare (s : A.T.Walk A.i j pc A.m b rs) (hp : pc < A.N)
    (hc : A.line pc = check p x) (hx : b.lookup x = some v) :
    A.T.Walk A.i (j+1) (pc+1) A.m ((p,ind (v % 2^32 ≠ 2^31))::b) rs := by
  refine s.alu (ns:=[v,2^31]) A.text (Nat.blt_eq.mpr hp) hc ?_ rfl rfl (a_ne _ _)
  simp only [vals,opd,hx]

theorem conj {P Q : Prop} [Decidable P] [Decidable Q]
    (s : A.T.Walk A.i j pc A.m b rs) (hp : pc < A.N)
    (hc : A.line pc = both p x y)
    (hx : b.lookup x = some (ind P)) (hy : b.lookup y = some (ind Q)) :
    A.T.Walk A.i (j+1) (pc+1) A.m ((p,ind (P ∧ Q))::b) rs := by
  refine s.alu (ns:=[ind P,ind Q]) A.text (Nat.blt_eq.mpr hp) hc ?_ rfl rfl ind_and
  simp only [vals,opd,hx,hy]

namespace Stage

/-- Either skip the group, or retain the first predicate for the
individual tests. The last two groups use it without recomputing it. -/
theorem allFour (s : Stage A (A.g.pc q) A.g.count (4*q)) (hq : q < A.g.count) :
    Nonempty (Stage A (A.g.pc (q+1)) A.g.count (4*(q+1))) ∨
    ∃ t : Stage A (A.g.pc q+8) A.g.count (4*q),
      t.b.lookup (A.g.pred q) = some (ind (t.V q 0 % 2^32 ≠ 2^31)) := by
  obtain ⟨lo,hi,next,lim,h,-⟩ := A.code.group _ hq
  have data := s.regs _ hq
  have lt : A.g.data + 4*q + 4 ≤ A.g.pred q := by unfold Layout.tmp at lo; omega
  have a := compare (A:=A) s.walk (by omega) h.a (data 0 (by decide))
  have b := compare (A:=A) a (by omega) h.b ((lookup_ne (by omega)).trans (data 1 (by decide)))
  have ab := conj (A:=A) b (by omega) h.ab ((lookup_ne (by omega)).trans lookup_head) lookup_head
  have c := compare (A:=A) ab (by omega) h.c (v:=s.V q 2) (by
    iterate 3 rw [lookup_ne (by omega)]
    exact data 2 (by decide))
  have abc := conj (A:=A) c (by omega) h.abc ((lookup_ne (by omega)).trans lookup_head) lookup_head
  have d := compare (A:=A) abc (by omega) h.d' (v:=s.V q 3) (by
    iterate 5 rw [lookup_ne (by omega)]
    exact data 3 (by decide))
  have abcd := conj (A:=A) d (by omega) h.abcd ((lookup_ne (by omega)).trans lookup_head) lookup_head
  have p := abcd.branch A.text (Nat.blt_eq.mpr (by omega)) h.skip lookup_head
  split at p
  next =>
    right
    refine ⟨s.move p (by omega) ?_,?_⟩
    · intro x hx
      iterate 7 rw [lookup_ne (by omega)]
    · change List.lookup _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: s.b) = _
      iterate 6 rw [lookup_ne (by omega)]
      exact lookup_head
  next pass =>
    have yes := ind_ne.mp pass
    left
    let t := s.move p (by omega) (by
      intro x hx
      iterate 7 rw [lookup_ne (by omega)])
    refine ⟨t.checked ?_⟩
    intro a ha w hw wk nw
    have eq : a = q := by omega
    subst a
    change s.V q w % 2^32 ≠ 2^31
    interval_cases w
    · exact yes.1.1.1
    · exact yes.1.1.2
    · exact yes.1.2
    · exact yes.2

end Stage
end Lachesis.AllReduce.Poll
