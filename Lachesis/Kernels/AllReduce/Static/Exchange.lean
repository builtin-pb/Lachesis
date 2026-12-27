import Kernels.AllReduce.Meet.Positions
import Kernels.AllReduce.Meet.Offers

/-! # One shuffle from each of the two butterflies

Each offer carries an unrounded 32-bit word. The two sequences of
shuffle instructions use the same lane rule and different registers.
-/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {Q : H.Prefix t} {j r n x a b c k : Nat}

theorem WarpAdds.send_lt {R} (h : WarpAdds R a b c) (start : R a < 2^32)
    (hk : k < 5) : R (Norm.sendReg a b k) < 2^32 := by
  interval_cases k
  · exact start
  · exact AluOp.gives_f32_lt h.add16
  · exact AluOp.gives_f32_lt h.add8
  · exact AluOp.gives_f32_lt h.add4
  · exact AluOp.gives_f32_lt h.add2

namespace Norm

theorem Inputs.step {u R y} (h : Inputs u b R y) (hk : k < 5) :
    Operand u (stride k) (R (b+3*k)) (y k) := by
  interval_cases k
  · exact h.at16
  · exact h.at8
  · exact h.at4
  · exact h.at2
  · exact h.at1

namespace Plan
variable (A : Plan Q j r n x t.2.2.val)

/-- In pass beginning at meeting m, step k sends one register and writes
the selected partner's word into register b+3*k. -/
def Exchanges (m a b k : Nat) : Prop := ∃ y : Told,
    Meet.Stages (S:=S) t (m+k) (A.R (sendReg a b k)%2^32) y (Q.recd (A.pos (m+k))) ∧
    Operand t.2.2.val (stride k) (A.R (b+3*k)) y

theorem first_exchange (hk : k < 5) : A.Exchanges 1 95 280 k := by
  refine ⟨A.sh k,?_,?_⟩
  · have eq : A.R (sendReg 95 280 k) = A.W (sendReg 95 280 k) := by
      by_cases z : k = 0
      · subst k
        exact (A.early 95 (by decide)).trans A.input.symm
      apply A.middle <;> unfold sendReg <;> split <;> omega
    rw [A.first_at hk,eq]
    exact Meet.exchange
  · rw [A.middle _ (by omega) (by omega)]
    exact A.pass.step hk

theorem second_exchange (hk : k < 5) : A.Exchanges 7 301 305 k := by
  refine ⟨A.sh' k,?_,?_⟩
  · have eq : A.R (sendReg 301 305 k) = A.W (sendReg 301 305 k) := by
      apply A.middle <;> unfold sendReg <;> split <;> omega
    rw [A.second_at hk,eq]
    exact Meet.exchange
  · rw [A.middle _ (by omega) (by omega)]
    exact A.pass'.step hk

theorem offered_at (ha : Q.Aligned) {q z e}
    (exit : H.X.ev e = .own t q z .exit) {m} (hm : m < 12) : A.pos m < Q.cut := by
  obtain ⟨i,_,rfl,_⟩ := H.own exit
  have h := Q.exit_at_end ha exit (A.front.join A.back)
  have present := Q.seen ha exit
  have prior := A.before hm
  unfold afterGrid at h
  split_ifs at h <;> omega

end Plan

theorem partner {q l b : Nat} (hl : l < 32) (hb : b < 32)
    (tid : t.2.2.val = 32*q+l) {u : S.Thread} (peer : u.2.2.val = 32*q+(l ^^^ b)) :
    (S.prog.env u).lane = source t.2.2.val b := by
  have fit : l ^^^ b < 32 := Nat.xor_lt_two_pow (n:=5) hl hb
  apply Fin.ext
  simp only [Env.lane,History.env_tid,source,show t.2.2.val%32 = l by omega,
    show u.2.2.val%32 = l ^^^ b by omega]
  have sh : shflSrc .bfly l b 31 = (l ^^^ b,true) := by
    simp [shflSrc,Nat.mod_eq_of_lt hb,show l ^^^ b ≤ 31 by omega]
  rw [sh]
  exact (Nat.mod_eq_of_lt fit).symm

end Norm
end Lachesis.AllReduce
