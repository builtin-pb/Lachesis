import Kernels.AllReduce.Static.Exchange
import Kernels.AllReduce.Static.Value
import Kernels.AllReduce.ResultLinked

/-! # Every lane hears the correct partner in each pass -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C}
  (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)
  (complete : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)

include complete aligned

private theorem replies {j r row m a b : Nat} (U : Nat → Nat → Nat)
    (at_ : ∀ i < 896, ∃ (t : S.Thread) (hn : 8 ≤ t.1.val%16),
      t.1.val = norm j r ∧ t.2.1.val = row ∧ t.2.2.val = i ∧ U i = (N t hn).R)
    (last : m ≤ 7)
    (step : ∀ t hn, ∀ k < 5, (N t hn).Exchanges m a b k)
    (fits : ∀ i < 896, ∀ k < 5, U i (Norm.sendReg a b k) < 2^32) :
    ∀ q < 28, Replies (fun i => U (32*q+i)) a b := by
  intro q hq
  have pass (k : Nat) (hk : k < 5) (l : Nat) (hl : l < 32) :
      U (32*q+l) (b+3*k) = U (32*q+(l ^^^ Norm.stride k)) (Norm.sendReg a b k) := by
    have dist : Norm.stride k < 32 := (Nat.div_le_self 16 (2^k)).trans_lt (by decide)
    have small : l ^^^ Norm.stride k < 32 := Nat.xor_lt_two_pow (n:=5) hl dist
    have hi : 32*q+(l ^^^ Norm.stride k) < 896 := by omega
    obtain ⟨t,ht,kt,ct,lt,et⟩ := at_ (32*q+l) (by omega)
    obtain ⟨u,hu,ku,cu,lu,eu⟩ := at_ _ hi
    obtain ⟨_,_,_,tx⟩ := complete t
    obtain ⟨_,_,_,ux⟩ := complete u
    obtain ⟨y,st,read⟩ := step t ht k hk
    obtain ⟨z,su,_⟩ := step u hu k hk
    have before : m+k < 12 := by omega
    have got := Meet.offered ((N t ht).offered_at (aligned t) tx before) st
    have sent := Meet.offered ((N u hu).offered_at (aligned u) ux before) su
    have same : (S.prog.env u).meet full (m+k) = (S.prog.env t).meet full (m+k) := by
      rw [meet,meet,kt,ku,ct,cu,show u.2.2.val/32 = t.2.2.val/32 by omega]
    rw [same] at sent
    have offer := (H.issued.2.1 _ _ _ _ _ _ _ got (Norm.source t.2.2.val (Norm.stride k)) _).mpr
      ⟨u,_,0,0,z.ins,sent,Norm.partner hl dist lt lu⟩
    have eq := read _ offer
    have fit := fits _ hi k hk
    rw [eu] at fit
    rw [et,eu]
    exact eq.trans (Nat.mod_eq_of_lt fit)
  exact ⟨pass 0 (by decide),pass 1 (by decide),pass 2 (by decide),pass 3 (by decide),pass 4 (by decide)⟩

include K in
theorem linked : N.Linked := by
  intro j n row r rows lt hr U at_
  have sums := subtotal P aligned K N complete rows lt hr U at_
  refine ⟨replies P aligned N complete U at_ (m:=1) (by decide)
    (fun t ht _ hk => (N t ht).first_exchange hk) ?_,
    replies P aligned N complete U at_ (m:=7) (by decide)
      (fun t ht _ hk => (N t ht).second_exchange hk) ?_,sums⟩
  · intro i hi k hk
    obtain ⟨t,ht,_,_,_,eq⟩ := at_ i hi
    rw [eq]
    exact (N t ht).data.first.send_lt (AluOp.gives_f32_lt (N t ht).data.square3.add1) hk
  · intro i hi k hk
    have start : U i 301 < 2^32 := by
      rw [sums i hi]
      split
      · obtain ⟨u,hu,_,_,_,eq⟩ := at_ (32*(i%32)) (by omega)
        rw [eq]
        exact AluOp.gives_f32_lt (N u hu).data.first.add1
      · decide
    obtain ⟨t,ht,_,_,_,eq⟩ := at_ i hi
    rw [eq] at start ⊢
    exact (N t ht).data.second.send_lt start hk

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.linked
