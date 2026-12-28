import Kernels.FA4Backward.Main.ComputeValueRanges
import Kernels.FA4Backward.Main.ComputeValueDelayBody

/-! # Changing shape at the high score columns -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad}

theorem Matrix.past_query (b : Matrix D H pos t c r d e z k)
    (lo : 64 ≤ d) (up : d < 128) (hi : i < work D t)
    (lt : dqAt D t i 1 7 < k) : Reuse D t i k := by
  have hl := b.lo
  have hu := b.hi
  cases b.step with
  | value | key | gv => omega
  | score =>
    left
    simp only [scoreAt,dqAt,more,Nat.succ_ne_zero,↓reduceIte] at lt ⊢
    split_ifs at * <;> omega
  | @query s q j hs hq hj =>
    have le (r : Nat) : 26 ≤ (if r = more D t then 26 else 50 : Nat) ∧
        (if r = more D t then 26 else 50 : Nat) ≤ 50 := by split_ifs <;> decide
    have turn : i < s := by
      unfold dqAt at lt
      rcases lt_trichotomy i s with before|rfl|after
      · exact before
      · omega
      have := le i
      have := le s
      omega
    by_cases mid : i+2 < work D t
    · left
      refine ⟨mid,?_⟩
      have := le s
      simp only [scoreAt,dqAt,Nat.succ_ne_zero,↓reduceIte]
      omega
    right
    refine ⟨by omega,?_⟩
    have eq : s = i+1 := by omega
    subst s
    unfold dqAt
    omega

theorem Matrix.as_product (b : Matrix D H pos t c r d e z k) :
    ∃ product : Product t, Data D H pos c r d e t (site D t k) product.x.issue := by
  obtain ⟨p,slot,u,v,h,rfl,_⟩ := b.source
  exact ⟨p,by rw [h.op]; exact b.act⟩

theorem Matrix.feed {op : AsyncOp}
    (b : Matrix D H pos t c r d e z k)
    (path : Load.Evidence D H pos) (dest : Data D H pos c r d a u n op)
    (head : Header D H pos t u n j)
    (le : k ≤ j) : H.X.BaseCause e a := by
  obtain ⟨p,prod⟩ := b.as_product
  exact head.used (product:=p) path prod.work prod.payload.1.1 (prod.touch.cell D) le dest

theorem Matrix.high_pair (s : Matrix D H pos t c r d a 0 x)
    (q : Matrix D H pos t c r d e 64 y)
    (path : Load.Evidence D H pos) (root : Pairing D t c) :
    x < y ∧ H.X.BaseCause a e ∨ y < x ∧ H.X.BaseCause e a := by
  cases s.step with
  | @score i k hi hk =>
    cases q.step with
    | @query j l m hj hl hm =>
      by_cases lo : i ≤ j
      · have early : scoreAt i k ≤ scoreAt i 7 := by unfold scoreAt; split <;> omega
        have late : dvAt i 0 ≤ dqAt D t j l m := by unfold dvAt dqAt; split_ifs <;> omega
        obtain ⟨p,prod⟩ := s.as_product
        exact .inl ⟨by unfold scoreAt dqAt; split_ifs <;> omega,
          to_packed (x:=0) (product:=p) path root.toSelected prod q.act hi early
            (by change site D t (dvAt i 0) ≤ _; unfold site; omega)⟩
      by_cases next : i=j+1
      · subst i
        obtain ⟨p,prod⟩ := s.as_product
        refine .inl ⟨?_,next_score_body (product:=p) path root.toSelected prod q.act hi ?_ ?_⟩
        · unfold scoreAt dqAt more; split_ifs <;> omega
        · unfold scoreAt; split_ifs <;> omega
        unfold site dqAt; omega
      have lt : dqAt D t j 1 7 < scoreAt i k := by
        unfold scoreAt dqAt; split_ifs <;> omega
      have reuse := s.past_query q.lo q.hi hj lt
      obtain ⟨p,prod⟩ := q.as_product
      refine .inr ⟨?_,from_query (product:=p) path root.toSelected prod s.act ?_ reuse⟩
      · unfold scoreAt dqAt; split_ifs <;> omega
      unfold dqAt; omega

theorem matrix_pair (s : Matrix D H pos t c r d a x i)
    (q : Matrix D H pos t c r d e y j)
    (path : Load.Evidence D H pos) (root : Pairing D t c)
    (wr : H.X.Writes a) : Encounter H a e (2*i) (2*j) := by
  by_cases eq : x=y
  · subst y; exact same_stream s q path wr
  rcases s.separate q eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases s.high_pair q path root with ⟨lt,edge⟩|⟨lt,edge⟩
    · exact ahead (by omega) edge
    exact behind (by omega) edge
  rcases q.high_pair s path root with ⟨lt,edge⟩|⟨lt,edge⟩
  · exact behind (by omega) edge
  exact ahead (by omega) edge

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.matrix_pair
