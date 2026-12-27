import Kernels.AllReduce.Poll.Each

/-! # Iterating the same group and the same suffix reload -/

namespace Lachesis.AllReduce.Poll.Stage

variable {A : Input} {q : Nat}

theorem initial (A : Input) (q : Nat) (hq : q ≤ A.g.count) :
    Nonempty (Stage A (A.g.start+q) q 0) := by
  induction q with
  | zero => exact ⟨start A⟩
  | succ q ih =>
    obtain ⟨s⟩ := ih (by omega)
    have := A.code.start
    have := A.code.bound
    exact s.load hq (by omega) (A.code.loads _ hq) (by intros; omega)
      (by intros; omega) (by intros; omega)

theorem slow (s : Stage A (A.g.pc q+8) A.g.count (4*q))
    (test : s.b.lookup (A.g.pred q) = some (Flow.ind (s.V q 0 % 2^32 ≠ 2^31)))
    (hq : q < A.g.count) :
    Nonempty (Stage A (A.g.pc q+26+A.g.extra q) A.g.count (4*(q+1))) := by
  obtain ⟨lo,hi,next,lim,-,h,later,_⟩ := A.code.group _ hq
  have loop (i : Nat) (hi' : i ≤ 3) : Nonempty
      (Stage A (A.g.pc q+8+A.g.extra q+3+5*i) A.g.count (4*q+(i+1))) := by
    induction i with
    | zero => exact s.first test hq (by omega) lo (by omega) h
    | succ i ih =>
      obtain ⟨t⟩ := ih (by omega)
      have r := t.later hq (by omega) (by omega) (by omega) (by omega) (later i hi')
      exact r
  convert loop 3 le_rfl using 2; omega

theorem suffix (s : Stage A (A.g.pc q+26+A.g.extra q) A.g.count (4*(q+1)))
    (hq : q < A.g.count) (i : Nat) (hi : i ≤ A.g.count-(q+1)) :
    Nonempty (Stage A (A.g.pc q+26+A.g.extra q+i) A.g.count (4*(q+1))) := by
  induction i with
  | zero => exact ⟨s⟩
  | succ i ih =>
    obtain ⟨t⟩ := ih (by omega)
    obtain ⟨-,-,next,lim,-,-,-,load⟩ := A.code.group _ hq
    exact t.load (pc:=A.g.pc q+26+A.g.extra q+i) (q:=q+1+i) (by omega) (by omega) (load _ hi)
      (by intros; omega) (by intros; omega) (by intros; omega)

theorem run (A : Input) (q : Nat) (hq : q ≤ A.g.count) :
    Nonempty (Stage A (A.g.pc q) A.g.count (4*q)) := by
  induction q with
  | zero => rw [A.code.start]; exact initial A _ le_rfl
  | succ q ih =>
    obtain ⟨s⟩ := ih (by omega)
    rcases s.allFour hq with hit|⟨t,test⟩
    · exact hit
    obtain ⟨u⟩ := t.slow test hq
    rw [(A.code.group q hq).next]
    exact u.suffix hq _ le_rfl

end Lachesis.AllReduce.Poll.Stage
