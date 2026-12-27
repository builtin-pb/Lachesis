import Kernels.DeepSeekRouter.Producer.Token
import Kernels.DeepSeekRouter.Producer.Words
import Kernels.DeepSeekRouter.Numeric.Widen

/-! # Actual inputs and butterfly weights for a row of traces -/

namespace Lachesis.Router.Producer.Token
open Front Flow

variable {g : Gate} {k : KLaunch} {r : Nat} {S : Launches}
  {W : Token g k S r} {sums : Nat → Nat}

theorem lane_index (W : Token g k S r) {i : Nat} (hi : i < 32) :
    Producer.lane (W.lane i) = i := by
  unfold Producer.lane
  rw [W.thread _ (by omega),Nat.mod_eq_of_lt hi]

theorem rounds_eq (W : Token g k S r) {i : Nat} (hi : i < 32) :
    rounds (W.lane i) = 36 := ite_eq_left (W.zero i hi)

theorem Received.warp (R : W.Received sums) {i j : Nat} (hi : i < 32) (hj : j < 36)
    (q : Fin 32) :
    ((W.d i).told j).ins q = some ⟨site g j,(W.d q.val).offer j⟩ := by
  have h := R.joined i (by omega) j (by rw [W.rounds_eq hi]; exact hj) q
  rwa [Nat.div_eq_of_lt hi,Nat.zero_mul,Nat.zero_add] at h

private theorem wide {e x : Nat}
    (hw : Widen g (gateWord g k r e) x)
    (hf : (Float.f32.ex false (logit g k r e)).fin = true) :
    x = logit g k r e := by
  cases g
  · exact Eq.symm hw
  · exact Numeric.widen_bits (Nat.mod_lt _ (by decide : 0 < 256^2)) hf hw

theorem Received.scores (R : W.Received sums) (hr : Regular g k r) (i : Nat) (hi : i < 256) :
    Score (logit g k r i) (Router.bias k i) (W.value i) (W.correction i) (W.score i) := by
  let s := (W.d i).phase.scores
  have hc : s.correction = Router.bias k i := by
    have h := (W.d i).phase.scores.correctionRead
    rw [R.bias i hi] at h
    exact Eq.trans h (Nat.mod_eq_of_lt (word_lt _ _))
  have hw : s.raw = gateWord g k r i := by
    have h := (W.d i).phase.scores.logitRead
    rw [R.gate i hi] at h
    have bound : gateWord g k r i < 2^(8*g.width) := by
      cases g
      · exact word_lt _ _
      · exact Nat.mod_lt _ (by decide : 0 < 256^2)
    exact Eq.trans h (Nat.mod_eq_of_lt bound)
  have hx := s.widened
  rw [hw] at hx
  have hx' := wide hx (hr i hi).1
  rw [← hx',← hc]
  exact s.compute

def stage (W : Token g k S r) (j i : Nat) :=
  if hi : i < 32 then (W.choice i hi).sum.stage j else 0

theorem Received.first_stage (R : W.Received sums) (ok : ∀ i < 8, W.expert i < 256)
    (i : Nat) (hi : i < 32) :
    W.stage 0 i = if i < 8 then W.value (W.expert i) else 0 := by
  rw [stage,dite_eq_left hi]
  have h := (W.choice i hi).loaded
  rw [W.lane_index hi] at h
  by_cases e : i < 8
  · have he := ok i e
    rw [expert,dite_eq_left e] at he
    rw [ite_eq_left e,R.sigmoid i e he] at h
    rw [ite_eq_left e,expert,dite_eq_left e]
    exact Eq.trans h (Nat.mod_eq_of_lt (W.d _).phase.scores.valueBound)
  · rw [ite_eq_right e] at h ⊢; assumption

theorem Received.bound (R : W.Received sums) (ok : ∀ i < 8, W.expert i < 256)
    (i : Nat) (hi : i < 32) (j : Nat) (hj : j ≤ 5) :
    W.stage j i < 2^32 := by
  cases j with
  | zero =>
    rw [R.first_stage ok i hi]
    split
    · exact (W.d _).phase.scores.valueBound
    exact Nat.two_pow_pos _
  | succ j =>
    obtain ⟨_,_,h⟩ := (W.choice i hi).sum.plus j (by omega)
    rw [stage,dite_eq_left hi]
    exact AluOp.gives_f32_lt h

theorem Received.weights (R : W.Received sums) (ok : ∀ i < 8, W.expert i < 256) :
    Weights g W.value W.expert W.weight := by
  refine ⟨W.stage,R.first_stage ok,?_,?_⟩
  · intro j hj i hi
    let u := W.lane i
    let q := partner u j
    have hq : q.val = i ^^^ (16 >>> j) := by
      change (Producer.lane (W.lane i) ^^^ (16 >>> j)) % 32 = _
      rw [Nat.mod_eq_of_lt (partner_lt (W.lane i) j),W.lane_index hi]
    obtain ⟨o,ho,add⟩ := (W.choice i hi).sum.plus j hj
    have hf := R.warp hi (show 31+j < 36 by omega) q
    rw [(W.d i).told_stage (W.zero i hi) j hj,(W.d q.val).offer_stage (W.zero q.val q.isLt) j hj] at hf
    have hh : ((W.choice i hi).sum.told j).ins q =
        some ⟨site g (31+j),W.stage j q.val % 2^32⟩ := by
      rw [stage,dite_eq_left q.isLt]
      exact hf
    rw [Nat.mod_eq_of_lt (R.bound ok q.val q.isLt j (by omega))] at hh
    have eq := Option.some.inj (ho.symm.trans hh)
    subst o
    rw [← hq]
    change Plus (W.stage j i) (W.stage j q.val) (W.stage (j+1) i)
    simp only [stage,dite_eq_left hi,dite_eq_left q.isLt] at *
    exact add
  · intro i hi
    have hn : i < 32 := by omega
    obtain ⟨p,q,y,hp,hq,hy,hw⟩ := (W.choice i hn).normalized
    rw [stage,dite_eq_left hn,stage,dite_eq_left hn,weight,dite_eq_left hi,Nat.mod_eq_of_lt (narrow_lt hw)]
    exact ⟨p,q,y,hp,hq,hy,hw⟩

end Lachesis.Router.Producer.Token
