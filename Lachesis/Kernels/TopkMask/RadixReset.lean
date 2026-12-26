import Kernels.TopkMask.RadixSchedule
import Kernels.TopkMask.RadixShared

/-! # The block's reset decision

The returning increment leaves a ticket in the leader's register. A
single store at K921 and the rendezvous at K927 make the following
branch uniform. The criterion is stated in terms of the increment,
not any later value of the counter. -/

namespace Lachesis.TopkMask
open Front Exec Radix Classical

/-- K918–921 including the final store width. -/
def resetFlag (old target : Nat) : Nat :=
  AluOp.apply .selp [1, 0, AluOp.apply (.setp .eq 32 true)
    [AluOp.apply (.add 32) [old, 1], target]] % 2^32

/-- K928–930. Every lane which reads the leader's flag falls through
the branch exactly when that leader had the final ticket. -/
theorem Counter.flag {I : Ids} {E : Type} {G : Exec I E} {A : Finset E} {fp : List I.Loc}
    {m old v : Nat} {a : E}
    (C : Counter G fp A) (h : G.Admitted) (ha : a ∈ A) (bound : 3*(m+1) ≤ 318)
    (rv : Loaded 4 (G.rv a) old) (flag : Transfer G (resetFlag old (3*(m+1))) v) :
    AluOp.apply (.setp .eq 32 true) [v, 0] = 0 ↔ G.rv a = .num (3*(m+1) - 1) := by
  have low : G.rank A a < 318 := (MbWord.rank_lt_card ha h).trans_le C.small
  rw [C.reads h ha] at rv ⊢
  change old = G.rank A a % 2^32 at rv
  rw [Nat.mod_eq_of_lt (by omega)] at rv
  have inc : AluOp.apply (.add 32) [old, 1] = G.rank A a + 1 := by
    rw [rv]
    exact Nat.mod_eq_of_lt (by omega)
  rw [flag.eq h, resetFlag, inc, setp_s32 (x := G.rank A a + 1) (y := 3*(m+1)) (by omega) (by omega)]
  by_cases e : G.rank A a + 1 = 3*(m+1)
  · rw [e]
    simp only [Cmp.test, beq_self_eq_true, ↓reduceIte]
    exact iff_of_true (by decide) (congrArg Val.num (by omega))
  · have ne : ((G.rank A a + 1 : Nat) : Int) ≠ (3*(m+1) : Nat) := by omega
    simp only [Cmp.test, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false (by decide) (fun eq => by have := Val.num.inj eq; omega)

end Lachesis.TopkMask
